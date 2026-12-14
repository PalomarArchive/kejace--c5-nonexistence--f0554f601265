module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part2b

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 3a (Case 4B Setup, `(4B-rat)`, and Non-Constant `f`)

Pure-kernel formalization of Section 5.2 (Case 4B: `w₁₂ ∣ Bhat`) of
`docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in `20261202-O1-s2-jc-topb0-r3`) over
**every infinite field `K` of arbitrary characteristic**:

- **Section 0:** The 4 disjoint variable triples `T_bot, T_3, T_0, T_M : Fin 3 → NonTop4`,
  exact 5-cube coordinate coincidences (`by decide`), and the 6-variable functional equation
  separation lemma `(4B-FE) → (4B-rat)` in pure polynomial form (no `FractionRing`).
- **Section 1:** Exact Case 4B identities `(4.3)` & `(4.4)`, elimination of **Subcase 4B-1**
  (`A|_{y₀ = 0, y₃ = 0} ≠ 0`), and derivation of **`(4B-rat)`** in Subcase 4B-2:
  `C k * Ã₁₀ * p(T_0) * q(T_M) = B* * q(T_0) * p(T_M)`,
  `C k' * Ã₀₁ * p(T_3) * q(T_M) = B* * q(T_3) * p(T_M)`,
  `C (k * k') * A₁₁ * p(T_bot) * q(T_M) = B* * q(T_bot) * p(T_M)`,
  with `IsRelPrime p q`, multiaffine `p, q : MvPolynomial (Fin 3) K`, and `y, z ∤ q`.
- **Section 2:** Complete elimination of **Subcase 4B-2, `f = p/q` non-constant**
  (`false_of_case4B_nonconst`): exact `a04V = ε → 0` identity `E⁻¹(U₁') = E⁻¹(U₂')`,
  killing `z ∣ p`, killing `z`-dependence when `z ∤ p` via `(0,1,0,1,1)`, reversal for `y`,
  and the 4-variable equation via `(0,0,0,1,0)` forcing `f` constant.

(Subcase 4B-2, `f` constant and the combined `false_of_case4B` live in `World2S2JcTopB0Part3b.lean`.)
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

section TopB0Part3a

variable {K : Type*} [Field K]

/-! ## Section 0. The Four Variable Triples `T_bot, T_3, T_0, T_M` and 5-Cube Coincidences -/

/-- The four pairwise disjoint variable triples in `V₁₂ = V₄' \ {w₁₂, y₀, y₃}`:
`T_bot = (b, w₁, w₂)`, `T_3 = (w₃, w₁₃, w₂₃)`, `T_0 = (w₀, w₀₁, w₀₂)`, `T_M = (w₀₃, y₂, y₁)`. -/
def tupleBot : Fin 3 → NonTop4 := ![bSub, w1Sub 1, w1Sub 2]
def tuple3   : Fin 3 → NonTop4 := ![w1Sub 3, w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)]
def tuple0   : Fin 3 → NonTop4 := ![w1Sub 0, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide)]
def tupleM   : Fin 3 → NonTop4 := ![w2Sub 0 3 (by decide), w3Sub 2, w3Sub 1]

/-- Swap of the 2nd and 3rd slots of a triple (`(x, y, z) ↦ (x, z, y)`). -/
def sw3 : Fin 3 → Fin 3 := ![0, 2, 1]

theorem sw3_involutive : Function.Involutive sw3 := by intro i; fin_cases i <;> decide
theorem sw3_injective : Function.Injective sw3 := sw3_involutive.injective

theorem tupleBot_injective : Function.Injective tupleBot := by decide
theorem tuple3_injective   : Function.Injective tuple3   := by decide
theorem tuple0_injective   : Function.Injective tuple0   := by decide
theorem tupleM_injective   : Function.Injective tupleM   := by decide

theorem revNonTop_tupleBot : ∀ i : Fin 3, revNonTop (tupleBot i) = tupleBot (sw3 i) := by decide
theorem revNonTop_tuple3   : ∀ i : Fin 3, revNonTop (tuple3 i)   = tuple0 (sw3 i)   := by decide
theorem revNonTop_tuple0   : ∀ i : Fin 3, revNonTop (tuple0 i)   = tuple3 (sw3 i)   := by decide
theorem revNonTop_tupleM   : ∀ i : Fin 3, revNonTop (tupleM i)   = tupleM (sw3 i)   := by decide

/-- Equivalence between `Fin 4 × Fin 3` and the 12 vertices of `V₁₂ = V₄' \ {w₁₂, y₀, y₃}`. -/
def v12Tuple (b : Fin 4) (i : Fin 3) : NonTop4 :=
  match b with
  | 0 => tupleBot i
  | 1 => tuple3 i
  | 2 => tuple0 i
  | 3 => tupleM i

theorem v12Tuple_injective : Function.Injective (fun p : Fin 4 × Fin 3 ↦ v12Tuple p.1 p.2) := by
  decide

theorem v12Tuple_ne_excluded : ∀ (b : Fin 4) (i : Fin 3),
    v12Tuple b i ≠ w12Sub ∧ v12Tuple b i ≠ w3Sub 0 ∧ v12Tuple b i ≠ w3Sub 3 := by decide

theorem v12_mem_range_v12Tuple : ∀ u : NonTop4,
    u ≠ w12Sub → u ≠ w3Sub 0 → u ≠ w3Sub 3 → ∃ p : Fin 4 × Fin 3, v12Tuple p.1 p.2 = u := by
  decide

/-- The 6 shared initial vertices between `U₀'|_{a₁₄ = 0}` and `L₁'`:
`upperInitMap 0 (tupleBot i) = lowerInitSub 1 (tuple0 i)` and
`upperInitMap 0 (tuple3 i) = lowerInitSub 1 (tupleM i)`! -/
theorem upper0_tupleBot_eq_lower1_tuple0 :
    ∀ i : Fin 3, upperInitMap 0 (tupleBot i) = lowerInitSub 1 (tuple0 i) := by decide

theorem upper0_tuple3_eq_lower1_tupleM :
    ∀ i : Fin 3, upperInitMap 0 (tuple3 i) = lowerInitSub 1 (tupleM i) := by decide

/-- Weight `≤ 2` checks for the triples. -/
theorem tupleBot_le2 : ∀ i : Fin 3, Cube.weight (tupleBot i).1 ≤ 2 := by decide
theorem tuple3_le2   : ∀ i : Fin 3, Cube.weight (tuple3 i).1 ≤ 2   := by decide
theorem tuple0_le2   : ∀ i : Fin 3, Cube.weight (tuple0 i).1 ≤ 2   := by decide
theorem tupleM_0_le2 : Cube.weight (tupleM 0).1 ≤ 2                := by decide

/-- Key 5-cube tuple coincidences for `E⁻¹(U₁') = E⁻¹(U₂')`:
`L₀'`'s `(T_0, T_M)` equal `U₁'`'s `(T_bot, T_3)`! -/
theorem lower0_tuple0_eq_upper1_tupleBot :
    ∀ i : Fin 3, lowerInitSub 0 (tuple0 i) = upperInitMap 1 (tupleBot i) := by decide

theorem lower0_tupleM_eq_upper1_tuple3 :
    ∀ i : Fin 3, lowerInitSub 0 (tupleM i) = upperInitMap 1 (tuple3 i) := by decide

/-- Key 5-cube initial vertices for Case 4B:
- `v01011 := lowerInitSub 0 (tupleM 2)` (`(0,1,0,1,1)`),
- `v00010 := lowerInitSub 4 (tuple3 0)` (`(0,0,0,1,0)`). -/
def v01011 : InitialVertex 4 := lowerInitSub 0 (tupleM 2)
def v00010 : InitialVertex 4 := lowerInitSub 4 (tuple3 0)

private theorem upperInitMap_012_bit_self :
    ∀ (k : Fin 5) (x : NonTop4), Cube.weight x.1 ≤ 2 → (upperInitMap k x).1 k = true := by decide

private theorem upper0_shared_disjoint :
    (∀ i : Fin 3, upperInitMap 0 (tuple0 i) ≠ a14V ∧ upperInitMap 0 (tupleBot i) ≠ a14V ∧
      upperInitMap 0 (tuple3 i) ≠ a14V) ∧
    (upperInitMap 0 (tupleM 0) ≠ a14V) ∧
    (∀ (b : Fin 4) (i : Fin 3) (j : Fin 3),
      (b = 2 ∨ (b = 3 ∧ i = 0)) →
      upperInitMap 0 (v12Tuple b i) ≠ lowerInitSub 1 (tupleBot j) ∧
      upperInitMap 0 (v12Tuple b i) ≠ lowerInitSub 1 (tuple3 j) ∧
      upperInitMap 0 (v12Tuple b i) ≠ lowerInitSub 1 (tuple0 j) ∧
      upperInitMap 0 (v12Tuple b i) ≠ lowerInitSub 1 (tupleM j)) ∧
    (∀ (i j : Fin 3),
      lowerInitSub 1 (tupleBot i) ≠ a14V ∧ lowerInitSub 1 (tuple3 i) ≠ a14V ∧
      lowerInitSub 1 (tuple0 i) ≠ a14V ∧ lowerInitSub 1 (tupleM i) ≠ a14V ∧
      lowerInitSub 1 (tupleBot i) ≠ upperInitMap 0 (tupleBot j) ∧
      lowerInitSub 1 (tupleBot i) ≠ upperInitMap 0 (tuple3 j) ∧
      lowerInitSub 1 (tuple3 i) ≠ upperInitMap 0 (tupleBot j) ∧
      lowerInitSub 1 (tuple3 i) ≠ upperInitMap 0 (tuple3 j)) := by
  refine ⟨fun i ↦ ⟨by revert i; decide, by revert i; decide, by revert i; decide⟩, by decide,
    fun b i j h ↦ ⟨by revert b i j h; decide, by revert b i j h; decide,
      by revert b i j h; decide, by revert b i j h; decide⟩,
    fun i j ↦ ⟨by revert i; decide, by revert i; decide, by revert i; decide, by revert i; decide,
      by revert i j; decide, by revert i j; decide, by revert i j; decide, by revert i j; decide⟩⟩

private theorem edgeY5_0_23_disjoint :
    (edgeY5 0 2 (by decide) ≠ a14V ∧ edgeY5 0 3 (by decide) ≠ a14V) ∧
    (∀ u : NonTop4, lowerInitSub 1 u ≠ edgeY5 0 2 (by decide) ∧
      lowerInitSub 1 u ≠ edgeY5 0 3 (by decide)) ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 →
      upperInitMap 0 u ≠ edgeY5 0 2 (by decide) ∧
      upperInitMap 0 u ≠ edgeY5 0 3 (by decide)) ∧
    (∀ u : NonTop4, lowerInitSub 2 u = edgeY5 0 2 (by decide) ↔ u = upSlot 2 0) ∧
    (∀ u : NonTop4, lowerInitSub 3 u = edgeY5 0 3 (by decide) ↔ u = upSlot 3 0) := by
  refine ⟨⟨by decide, by decide⟩,
    fun u ↦ ⟨by revert u; decide, by revert u; decide⟩,
    fun u h ↦ ⟨by revert u h; decide, by revert u h; decide⟩,
    by decide, by decide⟩

private theorem a14_not_L023 :
    ∀ (m : Fin 5), (m = 0 ∨ m = 2 ∨ m = 3) → ∀ u : NonTop4, lowerInitSub m u ≠ a14V := by decide

private theorem a04_not_L123 :
    ∀ (m : Fin 5), (m = 1 ∨ m = 2 ∨ m = 3) → ∀ u : NonTop4, lowerInitSub m u ≠ a04V := by decide

private theorem a01_not_L234 :
    ∀ (m : Fin 5), (m = 2 ∨ m = 3 ∨ m = 4) → ∀ u : NonTop4, lowerInitSub m u ≠ a01V := by decide

private theorem v01011_disjoint :
    v01011 ≠ a04V ∧ v01011 ≠ a01V ∧ v01011 ≠ a14V ∧ v01011 ≠ a34V ∧ v01011 ≠ u5V ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → upperInitMap 2 u ≠ v01011) ∧
    (∀ u : NonTop4, lowerInitSub 3 u ≠ v01011) ∧
    (∀ u : NonTop4, lowerInitSub 4 u ≠ v01011) ∧
    (∀ i : Fin 3, lowerInitSub 0 (tuple0 i) ≠ v01011) ∧
    lowerInitSub 0 (tupleM 0) ≠ v01011 ∧ lowerInitSub 0 (tupleM 1) ≠ v01011 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem v00010_disjoint :
    v00010 ≠ a04V ∧ v00010 ≠ a01V ∧ v00010 ≠ a14V ∧ v00010 ≠ a34V ∧ v00010 ≠ u5V ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → upperInitMap 1 u ≠ v00010 ∧ upperInitMap 2 u ≠ v00010) ∧
    (∀ u : NonTop4, lowerInitSub 3 u ≠ v00010) ∧
    (∀ i : Fin 3, lowerInitSub 4 (tupleM i) ≠ v00010) ∧
    lowerInitSub 4 (tuple3 1) ≠ v00010 ∧ lowerInitSub 4 (tuple3 2) ≠ v00010 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    fun u h ↦ ⟨by revert u h; decide, by revert u h; decide⟩,
    by decide, by decide, by decide, by decide⟩

theorem v12Tuple_eq_iff (b₁ b₂ : Fin 4) (i₁ i₂ : Fin 3) :
    v12Tuple b₁ i₁ = v12Tuple b₂ i₂ ↔ b₁ = b₂ ∧ i₁ = i₂ :=
  ⟨fun h ↦ Prod.mk.inj (v12Tuple_injective h), fun ⟨h1, h2⟩ ↦ by subst h1; subst h2; rfl⟩

theorem tupleBot_eq_v12 (i : Fin 3) : tupleBot i = v12Tuple 0 i := rfl
theorem tuple3_eq_v12   (i : Fin 3) : tuple3 i   = v12Tuple 1 i := rfl
theorem tuple0_eq_v12   (i : Fin 3) : tuple0 i   = v12Tuple 2 i := rfl
theorem tupleM_eq_v12   (i : Fin 3) : tupleM i   = v12Tuple 3 i := rfl

theorem tupleBot_eq_v12_fun : tupleBot = v12Tuple 0 := rfl
theorem tuple3_eq_v12_fun   : tuple3   = v12Tuple 1 := rfl
theorem tuple0_eq_v12_fun   : tuple0   = v12Tuple 2 := rfl
theorem tupleM_eq_v12_fun   : tupleM   = v12Tuple 3 := rfl

/-- Helper: build an assignment `NonTop4 → K` from four triples `(xBot, x3, x0, xM : Fin 3 → K)`
(with `0` on `{w12Sub, w3Sub 0, w3Sub 3}`). -/
def mkV12 (xBot x3 x0 xM : Fin 3 → K) : NonTop4 → K := fun u ↦
  if u = tupleBot 0 then xBot 0 else if u = tupleBot 1 then xBot 1 else if u = tupleBot 2 then xBot 2
  else if u = tuple3 0 then x3 0 else if u = tuple3 1 then x3 1 else if u = tuple3 2 then x3 2
  else if u = tuple0 0 then x0 0 else if u = tuple0 1 then x0 1 else if u = tuple0 2 then x0 2
  else if u = tupleM 0 then xM 0 else if u = tupleM 1 then xM 1 else if u = tupleM 2 then xM 2
  else 0

theorem mkV12_tupleBot (xBot x3 x0 xM : Fin 3 → K) (i : Fin 3) :
    mkV12 xBot x3 x0 xM (tupleBot i) = xBot i := by
  fin_cases i <;>
    simp [mkV12, tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff]

theorem mkV12_tuple3 (xBot x3 x0 xM : Fin 3 → K) (i : Fin 3) :
    mkV12 xBot x3 x0 xM (tuple3 i) = x3 i := by
  fin_cases i <;>
    simp [mkV12, tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff]

theorem mkV12_tuple0 (xBot x3 x0 xM : Fin 3 → K) (i : Fin 3) :
    mkV12 xBot x3 x0 xM (tuple0 i) = x0 i := by
  fin_cases i <;>
    simp [mkV12, tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff]

theorem mkV12_tupleM (xBot x3 x0 xM : Fin 3 → K) (i : Fin 3) :
    mkV12 xBot x3 x0 xM (tupleM i) = xM i := by
  fin_cases i <;>
    simp [mkV12, tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff]

theorem mkV12_v12Tuple (xBot x3 x0 xM : Fin 3 → K) (b : Fin 4) (i : Fin 3) :
    mkV12 xBot x3 x0 xM (v12Tuple b i) =
      match b with | 0 => xBot i | 1 => x3 i | 2 => x0 i | 3 => xM i := by
  fin_cases b <;> [exact mkV12_tupleBot _ _ _ _ i; exact mkV12_tuple3 _ _ _ _ i;
    exact mkV12_tuple0 _ _ _ _ i; exact mkV12_tupleM _ _ _ _ i]

/-- Any `F ∈ K[V₁₂]` that vanishes at `mkV12 xBot x3 x0 xM` for all `(xBot, x3, x0, xM)` is `0`. -/
theorem eq_zero_of_eval_mkV12_zero [Infinite K] {F : MvPolynomial NonTop4 K}
    (h12 : w12Sub ∉ F.vars) (h0 : w3Sub 0 ∉ F.vars) (h3 : w3Sub 3 ∉ F.vars)
    (hvan : ∀ xBot x3 x0 xM : Fin 3 → K, eval (mkV12 xBot x3 x0 xM) F = 0) :
    F = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_
  have heq : eval g F = eval (mkV12 (g ∘ tupleBot) (g ∘ tuple3) (g ∘ tuple0) (g ∘ tupleM)) F := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    obtain ⟨⟨b, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
    fin_cases b
    · exact (mkV12_tupleBot (g ∘ tupleBot) (g ∘ tuple3) (g ∘ tuple0) (g ∘ tupleM) i).symm
    · exact (mkV12_tuple3 (g ∘ tupleBot) (g ∘ tuple3) (g ∘ tuple0) (g ∘ tupleM) i).symm
    · exact (mkV12_tuple0 (g ∘ tupleBot) (g ∘ tuple3) (g ∘ tuple0) (g ∘ tupleM) i).symm
    · exact (mkV12_tupleM (g ∘ tupleBot) (g ∘ tuple3) (g ∘ tuple0) (g ∘ tupleM) i).symm
  rw [heq]; exact hvan _ _ _ _

/-- Polynomial evaluation of `F ∈ K[V₁₂]` at `(xBot, x3, x0, xM)` where some slots are fixed constants
and one triple is variable `X : Fin 3 → MvPolynomial (Fin 3) K`. -/
def specV12_3 (xBot x0 xM : Fin 3 → K) (F : MvPolynomial NonTop4 K) : MvPolynomial (Fin 3) K :=
  aeval (fun u : NonTop4 ↦
    if u = tuple3 0 then X 0 else if u = tuple3 1 then X 1 else if u = tuple3 2 then X 2
    else C (mkV12 xBot 0 x0 xM u)) F

theorem eval_specV12_3 (xBot x0 xM : Fin 3 → K) (F : MvPolynomial NonTop4 K) (x3 : Fin 3 → K) :
    eval x3 (specV12_3 xBot x0 xM F) = eval (mkV12 xBot x3 x0 xM) F := by
  unfold specV12_3
  rw [eval_aeval_eq]
  refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
  have hne : ∀ (b₁ b₂ : Fin 4) (i₁ i₂ : Fin 3), (b₁, i₁) ≠ (b₂, i₂) → v12Tuple b₁ i₁ ≠ v12Tuple b₂ i₂ := by decide
  by_cases h0 : u = tuple3 0
  · subst h0; simp [mkV12_tuple3]
  · by_cases h1 : u = tuple3 1
    · subst h1; simp [h0, mkV12_tuple3]
    · by_cases h2 : u = tuple3 2
      · subst h2; simp [h0, h1, mkV12_tuple3]
      · simp only [h0, h1, h2, ↓reduceIte, eval_C]
        by_cases hm : u = w12Sub ∨ u = w3Sub 0 ∨ u = w3Sub 3
        · rcases hm with rfl | rfl | rfl <;> simp [mkV12, tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12,
            (by decide : ∀ (b : Fin 4) (i : Fin 3), w12Sub ≠ v12Tuple b i),
            (by decide : ∀ (b : Fin 4) (i : Fin 3), w3Sub 0 ≠ v12Tuple b i),
            (by decide : ∀ (b : Fin 4) (i : Fin 3), w3Sub 3 ≠ v12Tuple b i)]
        · push Not at hm
          obtain ⟨⟨b, i⟩, rfl⟩ := v12_mem_range_v12Tuple u hm.1 hm.2.1 hm.2.2
          fin_cases b
          · simp [v12Tuple, mkV12_tupleBot]
          · fin_cases i
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact absurd rfl h2
          · simp [v12Tuple, mkV12_tuple0]
          · simp [v12Tuple, mkV12_tupleM]

theorem degreeOf_specV12_3_le (xBot x0 xM : Fin 3 → K) {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1) (i : Fin 3) :
    (specV12_3 xBot x0 xM F).degreeOf i ≤ 1 := by
  classical
  -- `specV12_3` evaluates `u ∉ range tuple3` to constants and `tuple3 j ↦ X j`, so its degree in `i` is `≤ F.degreeOf (tuple3 i) ≤ 1`!
  have hle : ∀ (P : MvPolynomial NonTop4 K),
      (specV12_3 xBot x0 xM P).degreeOf i ≤ P.degreeOf (tuple3 i) := by
    intro P
    unfold specV12_3
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun d hd ↦ ?_
    rw [P.as_sum, map_sum] at hd
    have hne : (∑ m ∈ P.support, aeval (fun u : NonTop4 ↦
        if u = tuple3 0 then X 0 else if u = tuple3 1 then X 1 else if u = tuple3 2 then X 2
        else C (mkV12 xBot 0 x0 xM u)) (monomial m (P.coeff m))).coeff d ≠ 0 :=
      MvPolynomial.mem_support_iff.mp hd
    rw [coeff_sum] at hne
    obtain ⟨m, hmP, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    -- Compute `aeval ... (monomial m c)`: it is a scalar multiple of `monomial (fun j ↦ m (tuple3 j)) 1`!
    have hmon : ∃ c : K, aeval (fun u : NonTop4 ↦
        if u = tuple3 0 then X 0 else if u = tuple3 1 then X 1 else if u = tuple3 2 then X 2
        else C (mkV12 xBot 0 x0 xM u)) (monomial m (P.coeff m)) =
        monomial (Finsupp.equivFunOnFinite.symm fun j : Fin 3 ↦ m (tuple3 j)) c := by
      rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod]
      have hterm_m : ∀ s : Finset NonTop4, ∃ (c : K) (e : Fin 3 →₀ ℕ),
          (∀ j : Fin 3, e j = if tuple3 j ∈ s then m (tuple3 j) else 0) ∧
          (∏ u ∈ s, aeval (fun u : NonTop4 ↦
            if u = tuple3 0 then X 0 else if u = tuple3 1 then X 1 else if u = tuple3 2 then X 2
            else C (mkV12 xBot 0 x0 xM u)) (X u ^ m u : MvPolynomial NonTop4 K)) = monomial e c := by
        intro s; induction s using Finset.induction_on with
        | empty => exact ⟨1, 0, fun j ↦ by simp, by simp⟩
        | @insert a s' has ih =>
          obtain ⟨c', e', he', hpr⟩ := ih
          rw [Finset.prod_insert has, hpr, map_pow, aeval_X]
          by_cases h0 : a = tuple3 0
          · subst h0
            refine ⟨c', e' + Finsupp.single 0 (m (tuple3 0)), fun j ↦ ?_, by
              simp only [↓reduceIte, X_pow_eq_monomial, monomial_mul, one_mul, add_comm]⟩
            fin_cases j <;> simp [he', has, (by decide : tuple3 1 ≠ tuple3 0), (by decide : tuple3 2 ≠ tuple3 0)]
          · by_cases h1 : a = tuple3 1
            · subst h1
              refine ⟨c', e' + Finsupp.single 1 (m (tuple3 1)), fun j ↦ ?_, by
                simp only [h0, ↓reduceIte, X_pow_eq_monomial, monomial_mul, one_mul, add_comm]⟩
              fin_cases j <;> simp [he', has, (by decide : tuple3 0 ≠ tuple3 1), (by decide : tuple3 2 ≠ tuple3 1)]
            · by_cases h2 : a = tuple3 2
              · subst h2
                refine ⟨c', e' + Finsupp.single 2 (m (tuple3 2)), fun j ↦ ?_, by
                  simp only [h0, h1, ↓reduceIte, X_pow_eq_monomial, monomial_mul, one_mul, add_comm]⟩
                fin_cases j <;> simp [he', has, (by decide : tuple3 0 ≠ tuple3 2), (by decide : tuple3 1 ≠ tuple3 2)]
              · refine ⟨(mkV12 xBot 0 x0 xM a) ^ m a * c', e', fun j ↦ ?_, by
                  simp only [h0, h1, h2, ↓reduceIte, ← map_pow, C_mul_monomial]⟩
                have hne_j : tuple3 j ≠ a := by fin_cases j <;> exact Ne.symm (by assumption)
                simp [he', hne_j]
      obtain ⟨c', e', he', hpr⟩ := hterm_m m.support
      rw [hpr, MvPolynomial.algebraMap_eq, C_mul_monomial]
      have heq : e' = Finsupp.equivFunOnFinite.symm fun j : Fin 3 ↦ m (tuple3 j) := by
        ext j; rw [he' j]; simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
        by_cases hm' : tuple3 j ∈ m.support
        · rw [if_pos hm']
        · rw [if_neg hm']; exact (Finsupp.notMem_support_iff.mp hm').symm
      exact ⟨P.coeff m * c', heq ▸ rfl⟩
    obtain ⟨c, hc⟩ := hmon
    rw [hc, coeff_monomial] at hterm
    split_ifs at hterm with hdeq
    · subst hdeq
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
      rw [MvPolynomial.degreeOf_eq_sup]
      exact Finset.le_sup (f := fun s : NonTop4 →₀ ℕ ↦ s (tuple3 i)) hmP
    · exact absurd rfl hterm
  exact (hle F).trans (hFdeg (tuple3 i))

/-- Pure-polynomial coprime factorization of any two nonzero multiaffine `Fin 3`-polynomials. -/
theorem exists_coprime_triple {p0 q0 : MvPolynomial (Fin 3) K}
    (hp0 : p0 ≠ 0) (hq0 : q0 ≠ 0)
    (hp0_deg : ∀ i : Fin 3, p0.degreeOf i ≤ 1) (hq0_deg : ∀ i : Fin 3, q0.degreeOf i ≤ 1) :
    ∃ p q g : MvPolynomial (Fin 3) K,
      p ≠ 0 ∧ q ≠ 0 ∧ g ≠ 0 ∧ p0 = g * p ∧ q0 = g * q ∧ IsRelPrime p q ∧
      (∀ i : Fin 3, p.degreeOf i ≤ 1) ∧ (∀ i : Fin 3, q.degreeOf i ≤ 1) := by
  obtain ⟨g, p, q, hp, hq, hq_ne, hirr⟩ := exists_coprime_factorization p0 q0 hq0
  have hp_ne : p ≠ 0 := right_ne_zero_of_mul (hp ▸ hp0)
  have hrel : IsRelPrime p q := by
    intro R hRp hRq
    by_contra hnu
    have hR_ne : R ≠ 0 := fun h0 ↦ hp_ne (zero_dvd_iff.mp (h0 ▸ hRp))
    obtain ⟨P, hP_irr, hPR⟩ := WfDvdMonoid.exists_irreducible_factor hnu hR_ne
    exact hirr P hP_irr ⟨hPR.trans hRp, hPR.trans hRq⟩
  refine ⟨p, q, g, hp_ne, hq_ne, left_ne_zero_of_mul (hp ▸ hp0), hp, hq, hrel, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact (degreeOf_dvd_le hp0 ⟨g, by rw [hp, mul_comm]⟩ i).trans (hp0_deg i)
  · exact (degreeOf_dvd_le hq0 ⟨g, by rw [hq, mul_comm]⟩ i).trans (hq0_deg i)

/-! ## Section 1. Case 4B: `(4.3)`–`(4.4)`, Subcase 4B-1, and `(4B-FE) → (4B-rat)` -/

/-- Exact Case 4B equation `(4.3)` from `(4.1)` when `d.Bhat = X w12Sub * Bstar`. -/
theorem case4B_eq_4_3 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q)
    {Bstar : MvPolynomial NonTop4 K} (hBhat_eq : d.Bhat = X w12Sub * Bstar)
    (a : InitialData 4 K) (hA : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0)
    (ha01 : a a01V ≠ 0) (hu5 : a u5V ≠ 0) (hz4 : lowerZ Q id a 4 ≠ 0) :
    a a04V ^ 2 * eval (upperProf Q a 0) (topASub Q) * eval (a ∘ lowerInitSub 0) Bstar *
        eval (upperProf Q a 1) Bstar * eval (a ∘ lowerInitSub 1) (topASub Q) =
      a a14V ^ 2 * eval (upperProf Q a 1) (topASub Q) * eval (a ∘ lowerInitSub 1) Bstar *
        eval (upperProf Q a 0) Bstar * eval (a ∘ lowerInitSub 0) (topASub Q) := by
  have h41 := cross_U0_U1_4_1 d a hA ha01 hz4
  have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
  have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
  have hU0_w12 : upperProf Q a 0 w12Sub = a a14V := by
    rw [upperProf_of_lt _ _ _ _ hlt0,
      show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide]
  have hU1_w12 : upperProf Q a 1 w12Sub = a a04V := by
    rw [upperProf_of_lt _ _ _ _ hlt1,
      show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide]
  rw [hBhat_eq, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X, eval_X,
    Function.comp_apply, Function.comp_apply,
    show lowerInitSub 0 w12Sub = u5V by decide, show lowerInitSub 1 w12Sub = u5V by decide,
    hU0_w12, hU1_w12] at h41
  exact mul_left_cancel₀ hu5 (by linear_combination h41)

/-- Exact Case 4B equation `(4.4)` from the `a14V^1` coefficient of `(4.3)` at `a14V = 0`! -/
theorem case4B_eq_4_4 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q)
    {Bstar A11 : MvPolynomial NonTop4 K}
    (hBhat_eq : d.Bhat = X w12Sub * Bstar)
    (hA12_eq : evalZeroVar w12Sub (topASub Q) = X (w3Sub 0) * X (w3Sub 3) * A11)
    (hA11_not : w12Sub ∉ A11.vars ∧ w3Sub 0 ∉ A11.vars ∧ w3Sub 3 ∉ A11.vars)
    (hBstar_not : w12Sub ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars)
    (a : InitialData 4 K) (ha14 : a a14V = 0)
    (hA : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0)
    (ha01 : a a01V ≠ 0) (ha04 : a a04V ≠ 0) (ha34 : a a34V ≠ 0) (hu5 : a u5V ≠ 0)
    (hBL0 : eval (a ∘ lowerInitSub 0) Bstar ≠ 0)
    (hBL4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0)
    (hBU1 : eval (upperProf Q a 1) Bstar ≠ 0) :
    eval (upperProf Q a 0) (pderiv w12Sub (topASub Q)) * eval (a ∘ lowerInitSub 1) (topASub Q) -
      a a01V * a u5V * eval (a ∘ lowerInitSub 1) Bstar * lowerZ Q id a 4 *
        eval (upperProf Q a 0) A11 = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  set Atilde := pderiv w12Sub (topASub Q)
  have hA_dec : topASub Q = X w12Sub * Atilde + X (w3Sub 0) * X (w3Sub 3) * A11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rw [hA12_eq] at h1; exact h1
  have hAt_deg : ∀ u : NonTop4, Atilde.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  have hAt_not12 : w12Sub ∉ Atilde.vars := notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub)
  let At00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde)
  let At10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde)
  let At01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) Atilde)
  let At11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) Atilde)
  have hAt_exp : Atilde = At00 + X (w3Sub 0) * At10 + X (w3Sub 3) * At01 + X (w3Sub 0) * X (w3Sub 3) * At11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAt_deg (w3Sub 3))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) Atilde).trans (hAt_deg (w3Sub 0)))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) Atilde).trans (hAt_deg (w3Sub 0)))
    rw [h2, h3] at h1; dsimp only [At00, At10, At01, At11]; linear_combination h1
  -- Vary `ε := a a14V` around `0`:
  let aε (ε : K) : InitialData 4 K := update a a14V ε
  have haε_Lm (m : Fin 5) (hm : m = 0 ∨ m = 2 ∨ m = 3) (ε : K) : aε ε ∘ lowerInitSub m = a ∘ lowerInitSub m := by
    funext u; dsimp only [Function.comp_apply, aε]
    rw [update_of_ne (a14_not_L023 m hm u)]
  have haε_L1_not3 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (aε ε ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R := by
    rw [← eval_rename, ← eval_rename]
    refine eval_update_of_notMem (fun hm ↦ ?_) _ _
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 1) R hm)
    exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
  have haε_U01_V12 (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
      (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 r u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]; rw [update_of_ne]; intro heq
      have hu' : upperInitMap r u = a14V := (upperInitMap_val_of_le2 r u hw).trans heq
      rcases hr with rfl | rfl
      · exact h12 ((upperInitMap_inj_on_le2 0 u w12Sub hw (by decide) (hu'.trans (by decide : a14V = upperInitMap 0 w12Sub))) ▸ hu)
      · have h1 := upperInitMap_012_bit_self 1 u hw
        have h2 : a14V.1 1 = false := by decide
        rw [hu', h2] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact absurd hu h0
      · rcases hr with rfl | rfl
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 2 (Or.inr (Or.inl rfl)) ε]
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 2 (Or.inr (Or.inl rfl)) ε]
      · rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 3 (Or.inr (Or.inr rfl)) ε]
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 3 (Or.inr (Or.inr rfl)) ε]
      · exact absurd hu h3
  -- Univariate polynomials in `ε` for `A(L_1')`, `A(L_4')`, `Bhat(L_4')`, and `pA1 * pA4 * A(U_0')`!
  let pA1 : Polynomial K := polyInVar a14V a (rename (lowerInitSub 1) (topASub Q))
  let pA4 : Polynomial K := polyInVar a14V a (rename (lowerInitSub 4) (topASub Q))
  let pB4 : Polynomial K := polyInVar a14V a (rename (lowerInitSub 4) d.Bhat)
  have hpA1_ev (ε : K) : pA1.eval ε = eval (aε ε ∘ lowerInitSub 1) (topASub Q) := by
    dsimp only [pA1]; rw [eval_polyInVar, eval_rename]
  have hpA4_ev (ε : K) : pA4.eval ε = eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
    dsimp only [pA4]; rw [eval_polyInVar, eval_rename]
  have hpB4_ev (ε : K) : pB4.eval ε = eval (aε ε ∘ lowerInitSub 4) d.Bhat := by
    dsimp only [pB4]; rw [eval_polyInVar, eval_rename]
  have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
  have hpA1_0 : pA1.eval 0 = eval (a ∘ lowerInitSub 1) (topASub Q) := by rw [hpA1_ev]; dsimp only [aε]; rw [hupd14]
  have hpA4_0 : pA4.eval 0 = eval (a ∘ lowerInitSub 4) (topASub Q) := by rw [hpA4_ev]; dsimp only [aε]; rw [hupd14]
  have hpB4_0 : pB4.eval 0 = eval (a ∘ lowerInitSub 4) d.Bhat := by rw [hpB4_ev]; dsimp only [aε]; rw [hupd14]
  let cN1 : K := -(a a01V * a u5V * eval (a ∘ lowerInitSub 1) Bstar)
  let pN4 : Polynomial K := Polynomial.C (-(a a04V * a a34V)) * pB4
  -- `z_1(ε) = ε * cN1 / pA1(ε)`, `z_4(ε) = pN4(ε) / pA4(ε)`:
  -- Multiply `A(U_0')(ε)` by `pA1(ε) * pA4(ε)`: it equals `X * qAU0`!
  let cU0 (R : MvPolynomial NonTop4 K) : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 0) R)
  let qAU0 : Polynomial K :=
    (pA1 * pA4 * cU0 At00 + Polynomial.X * Polynomial.C cN1 * pA4 * cU0 At10 +
      pA1 * pN4 * cU0 At01 + Polynomial.X * Polynomial.C cN1 * pN4 * cU0 At11) +
    Polynomial.C cN1 * pN4 * cU0 A11
  let cU1 (R : MvPolynomial NonTop4 K) : Polynomial K := Polynomial.C (MvPolynomial.eval (upperProf Q a 1) R)
  let z0 : K := lowerZ Q id a 0
  let qAU1 : Polynomial K :=
    Polynomial.C (a a04V) * (pA4 * (cU1 At00 + Polynomial.C z0 * cU1 At10) +
      pN4 * (cU1 At01 + Polynomial.C z0 * cU1 At11)) +
    Polynomial.C z0 * pN4 * cU1 A11
  -- Clear `(4.3)` by `pA4`:
  -- LHS * pA4 = `a04^2 * (X * qAU0) * Bstar(L_0') * Bstar(U_1')` (note `pA1` cancels!)
  -- RHS * pA4 = `X^2 * qAU1 * Bstar(L_1') * Bstar(U_0') * A(L_0')`!
  let pL : Polynomial K := Polynomial.X * qAU0 *
    Polynomial.C (a a04V ^ 2 * MvPolynomial.eval (a ∘ lowerInitSub 0) Bstar * MvPolynomial.eval (upperProf Q a 1) Bstar)
  let pR : Polynomial K := Polynomial.X ^ 2 * qAU1 *
    Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) Bstar * MvPolynomial.eval (upperProf Q a 0) Bstar * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q))
  have hp_eq : pL = pR := by
    refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * pA1 * pA4 * pB4)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
        (fun h0 ↦ hA 1 (by rw [← hpA1_0, h0, Polynomial.eval_zero])))
        (fun h0 ↦ hA 4 (by rw [← hpA4_0, h0, Polynomial.eval_zero])))
        (fun h0 ↦ hBL4 (by rw [← hpB4_0, h0, Polynomial.eval_zero]))) fun ε hε ↦ ?_)
    simp only [Polynomial.eval_mul, Polynomial.eval_X, hpA1_ev, hpA4_ev, hpB4_ev] at hε
    have hε0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε))
    have hA1ε := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε))
    have hA4ε := right_ne_zero_of_mul (left_ne_zero_of_mul hε)
    have hB4ε := right_ne_zero_of_mul hε
    have hA_all : ∀ m : Fin 5, eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · rw [haε_Lm 0 (Or.inl rfl) ε]; exact hA 0
      · exact hA1ε
      · rw [haε_Lm 2 (Or.inr (Or.inl rfl)) ε]; exact hA 2
      · rw [haε_Lm 3 (Or.inr (Or.inr rfl)) ε]; exact hA 3
      · exact hA4ε
    have hz4_eq : lowerZ Q id (aε ε) 4 = pN4.eval ε / eval (aε ε ∘ lowerInitSub 4) (topASub Q) := by
      rw [(lowerZ_eq_4_0 d (aε ε)).2.2.2.2]
      dsimp only [pN4, aε]; rw [update_of_ne (by decide : a04V ≠ a14V), update_of_ne (by decide : a34V ≠ a14V),
        Polynomial.eval_mul, Polynomial.eval_C, hpB4_ev]; ring
    have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by
      rw [hz4_eq]; dsimp only [pN4]; rw [Polynomial.eval_mul, Polynomial.eval_C, hpB4_ev]
      exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ha04 ha34)) hB4ε) hA4ε
    have hz1_eq : lowerZ Q id (aε ε) 1 = ε * cN1 / eval (aε ε ∘ lowerInitSub 1) (topASub Q) := by
      rw [(lowerZ_eq_4_0 d (aε ε)).2.1, hBhat_eq, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 w12Sub = u5V by decide, haε_L1_not3 Bstar hBstar_not.2.2 ε]
      dsimp only [aε, cN1]
      rw [update_of_ne (by decide : a01V ≠ a14V), update_of_ne (by decide : u5V ≠ a14V), update_self]; ring
    have hz0_eq : lowerZ Q id (aε ε) 0 = z0 := by
      dsimp only [z0]; rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, haε_Lm 0 (Or.inl rfl) ε]
    have hAt_c (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Atilde.vars)
        (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
        eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R :=
      haε_U01_V12 r hr R (fun hm ↦ hAt_not12 (hRs hm)) h0 h3 ε
    have hAU0 : eval (aε ε ∘ lowerInitSub 1) (topASub Q) * eval (aε ε ∘ lowerInitSub 4) (topASub Q) *
        eval (upperProf Q (aε ε) 0) (topASub Q) = ε * qAU0.eval ε := by
      conv_lhs => arg 2; rw [hA_dec, hAt_exp]
      simp only [map_add, map_mul, eval_X]
      have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt0,
        show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 0 1 by decide, show w3Sub 3 = upSlot 0 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hz1_eq, hz4_eq,
        hAt_c 0 (Or.inl rfl) At00 ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
          (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ hm)),
        hAt_c 0 (Or.inl rfl) At10 ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hAt_deg _)))
          (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ hm)),
        hAt_c 0 (Or.inl rfl) At01 ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
          (notMem_vars_evalZeroVar _ _)
          (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg _) (vars_evalZeroVar_subset _ _ hm)),
        hAt_c 0 (Or.inl rfl) At11 ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hAt_deg _)))
          (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg _) (vars_pderiv_sub _ _ hm)),
        haε_U01_V12 0 (Or.inl rfl) A11 hA11_not.1 hA11_not.2.1 hA11_not.2.2 ε]
      have hself : aε ε a14V = ε := update_self _ _ _
      dsimp only [qAU0, cU0]
      rw [hself]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hpA1_ev, hpA4_ev]
      field_simp [hA1ε, hA4ε]
    have hAU1 : eval (aε ε ∘ lowerInitSub 4) (topASub Q) * eval (upperProf Q (aε ε) 1) (topASub Q) =
        qAU1.eval ε := by
      conv_lhs => arg 2; rw [hA_dec, hAt_exp]
      simp only [map_add, map_mul, eval_X]
      have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt1,
        show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide,
        show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide), hz0_eq, hz4_eq,
        hAt_c 1 (Or.inr rfl) At00 ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
          (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ hm)),
        hAt_c 1 (Or.inr rfl) At10 ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hAt_deg _)))
          (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ hm)),
        hAt_c 1 (Or.inr rfl) At01 ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
          (notMem_vars_evalZeroVar _ _)
          (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg _) (vars_evalZeroVar_subset _ _ hm)),
        hAt_c 1 (Or.inr rfl) At11 ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hAt_deg _)))
          (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg _) (vars_pderiv_sub _ _ hm)),
        haε_U01_V12 1 (Or.inr rfl) A11 hA11_not.1 hA11_not.2.1 hA11_not.2.2 ε]
      have hne04 : aε ε a04V = a a04V := by dsimp only [aε]; rw [update_of_ne (by decide : a04V ≠ a14V)]
      dsimp only [qAU1, cU1]
      rw [hne04]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hpA4_ev]
      field_simp [hA4ε]; ring
    have h43 := case4B_eq_4_3 d hBhat_eq (aε ε) hA_all
      (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact ha01)
      (by dsimp only [aε]; rw [update_of_ne (by decide)]; exact hu5) hz4_ne
    rw [haε_Lm 0 (Or.inl rfl) ε, haε_L1_not3 Bstar hBstar_not.2.2 ε,
      haε_U01_V12 0 (Or.inl rfl) Bstar hBstar_not.1 hBstar_not.2.1 hBstar_not.2.2 ε,
      haε_U01_V12 1 (Or.inr rfl) Bstar hBstar_not.1 hBstar_not.2.1 hBstar_not.2.2 ε] at h43
    have ha04ε : aε ε a04V = a a04V := by dsimp only [aε]; rw [update_of_ne (by decide)]
    have ha14ε : aε ε a14V = ε := update_self _ _ _
    rw [ha04ε, ha14ε] at h43
    have hmul := congrArg (· * eval (aε ε ∘ lowerInitSub 4) (topASub Q)) h43
    simp only [Polynomial.eval_sub, pL, pR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hmul -
      a a04V ^ 2 * eval (a ∘ lowerInitSub 0) Bstar * eval (upperProf Q a 1) Bstar * hAU0 +
      ε ^ 2 * eval (a ∘ lowerInitSub 1) Bstar * eval (upperProf Q a 0) Bstar * eval (a ∘ lowerInitSub 0) (topASub Q) * hAU1
  -- Extract coefficient of `X^1`: RHS has `X^2 | pR`, so `(pL).coeff 1 = 0` ⇒ `qAU0.eval 0 = 0`!
  have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp_eq
  have hL1 : pL.coeff 1 = qAU0.eval 0 * (a a04V ^ 2 * eval (a ∘ lowerInitSub 0) Bstar * eval (upperProf Q a 1) Bstar) := by
    have hre : pL = Polynomial.X * (qAU0 * Polynomial.C (a a04V ^ 2 * MvPolynomial.eval (a ∘ lowerInitSub 0) Bstar * MvPolynomial.eval (upperProf Q a 1) Bstar)) := by
      dsimp only [pL]; ring
    rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C]
  have hR1 : pR.coeff 1 = 0 := by
    have hre : pR = Polynomial.X * (Polynomial.X * (qAU1 * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) Bstar *
      MvPolynomial.eval (upperProf Q a 0) Bstar * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q)))) := by dsimp only [pR]; ring
    rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]
  rw [hL1, hR1] at hc1
  have hq0 : qAU0.eval 0 = 0 := (mul_eq_zero.mp hc1).resolve_right
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha04) hBL0) hBU1)
  -- Express `qAU0.eval 0` in terms of `eval (upperProf Q a 0) Atilde` and `lowerZ Q id a 4`!
  have hz4_0 : pN4.eval 0 = eval (a ∘ lowerInitSub 4) (topASub Q) * lowerZ Q id a 4 := by
    rw [(lowerZ_eq_4_0 d a).2.2.2.2, mul_div_cancel₀ _ (hA 4)]
    dsimp only [pN4]; rw [Polynomial.eval_mul, Polynomial.eval_C, hpB4_0]; ring
  have hAt_U0 : eval (upperProf Q a 0) Atilde =
      eval (upperProf Q a 0) At00 + lowerZ Q id a 4 * eval (upperProf Q a 0) At01 := by
    have hy0_0 : upperProf Q a 0 (w3Sub 0) = 0 := by
      rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q a (by decide), (lowerZ_eq_4_0 d a).2.1,
        ha14, mul_zero, zero_mul, neg_zero, zero_div]
    have hy3_0 : upperProf Q a 0 (w3Sub 3) = lowerZ Q id a 4 := by
      rw [show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot Q a (by decide)]
    conv_lhs => rw [hAt_exp]
    simp only [map_add, map_mul, eval_X, hy0_0, hy3_0, zero_mul, add_zero]
  dsimp only [qAU0, cU0] at hq0
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    zero_mul, add_zero, hpA1_0, hpA4_0, hz4_0] at hq0
  refine mul_left_cancel₀ (hA 4) ?_
  rw [mul_zero]
  dsimp only [cN1] at hq0
  linear_combination hq0 + eval (a ∘ lowerInitSub 4) (topASub Q) * eval (a ∘ lowerInitSub 1) (topASub Q) * hAt_U0

/-- **Elimination of Subcase 4B-1:** In Case 4B (`w₁₂ ∣ Bhat`, `w₁₂ ∤ A`), we MUST have
`evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0`! -/
theorem case4B_A00_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q)
    (hB12 : evalZeroVar w12Sub d.Bhat = 0)
    (hA_y1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0) :
    evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  obtain ⟨A11, hA12_eq, hA11_w12, hA11_y0, hA11_y3, hA11_deg⟩ := lemma_4_1 d
  have hA11_ne : A11 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hA12_eq
    have hA_dvd : (X w12Sub : MvPolynomial NonTop4 K) ∣ topASub Q := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub); rw [hA12_eq, add_zero] at h1; exact ⟨_, h1⟩
    have hB_dvd : (X w12Sub : MvPolynomial NonTop4 K) ∣ topBSub Q := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub); rw [hB12, add_zero] at h1
      rw [d.hBeq, h1]; exact ⟨X (w3Sub 0) * X (w3Sub 3) * pderiv w12Sub d.Bhat, by ring⟩
    exact (irreducible_X_mv (K := K) w12Sub).not_isUnit ((coprime_topABSub_of_topB0 d.hyp).2.2 _ hA_dvd hB_dvd)
  set Bstar := pderiv w12Sub d.Bhat
  have hBhat_eq : d.Bhat = X w12Sub * Bstar := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub); rwa [hB12, add_zero] at h1
  have hBstar_ne : Bstar ≠ 0 := fun h0 ↦ d.hBhat_ne (by rw [hBhat_eq, h0, mul_zero])
  have hBstar_deg : ∀ u : NonTop4, Bstar.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (d.hBhat_deg u)
  have hBstar_not : w12Sub ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars :=
    ⟨notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub),
     fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm), fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)⟩
  by_contra hA00_ne
  -- Note `evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q)) ≠ 0` implies `evalZeroVar a01V (evalZeroVar a14V (rename (lowerInitSub 1) (topASub Q))) ≠ 0`!
  -- Show `A11 = 0` by varying `t := a a01V` in `(4.4)` on `{a14V = 0}` (setting `t = 0` kills `Atilde(U_0')`, then `t ≠ 0` kills `A11(U_0')`)!
  have hA1_01_14_ne : evalZeroVar a01V (evalZeroVar a14V (rename (lowerInitSub 1) (topASub Q))) ≠ 0 := by
    have heq : evalZeroVar a01V (evalZeroVar a14V (rename (lowerInitSub 1) (topASub Q))) =
        rename (lowerInitSub 1) (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub Q))) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, eval_evalZeroVar]
      have harg : update (update a a01V 0) a14V 0 ∘ lowerInitSub 1 =
          update (update (a ∘ lowerInitSub 1) (w3Sub 0) 0) (w3Sub 3) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases h3 : u = w3Sub 3
        · subst h3; rw [show lowerInitSub 1 (w3Sub 3) = a14V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ h3 (lowerInitSub_injective 1 (he.trans (by decide)))), update_of_ne h3]
          by_cases h0 : u = w3Sub 0
          · subst h0; rw [show lowerInitSub 1 (w3Sub 0) = a01V by decide, update_self, update_self]
          · rw [update_of_ne (fun he ↦ h0 (lowerInitSub_injective 1 (he.trans (by decide)))), update_of_ne h0]; rfl
      rw [harg, sub_self]
    rw [heq]; exact fun h0 ↦ hA00_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
  -- Also `evalZeroVar a14V (rename (lowerInitSub m) (topASub Q)) ≠ 0` for all `m`, and `a01V` only sits at `y₀` of `L_0', L_1'`!
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
  have hnot14_Lm (m : Fin 5) (hm : m = 0 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      a14V ∉ (rename (lowerInitSub m) R).vars := fun h ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h); exact a14_not_L023 m hm u heq
  have hnot01_Lm (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (R : MvPolynomial NonTop4 K) :
      a01V ∉ (rename (lowerInitSub m) R).vars := fun h ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h); exact a01_not_L234 m hm u heq
  have hnot01_L0 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
      a01V ∉ (rename (lowerInitSub 0) R).vars := fun h ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact hR ((lowerInitSub_injective 0 (heq.trans (by decide : a01V = lowerInitSub 0 (w3Sub 0)))) ▸ hu)
  have hnot14_L1 (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
      a14V ∉ (rename (lowerInitSub 1) R).vars := fun h ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
  have hnot01_L1 (R : MvPolynomial NonTop4 K) (hR : w3Sub 0 ∉ R.vars) :
      a01V ∉ (rename (lowerInitSub 1) R).vars := fun h ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h)
    exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : a01V = lowerInitSub 1 (w3Sub 0)))) ▸ hu)
  have hAL0_01 : evalZeroVar a01V (rename (lowerInitSub 0) (topASub Q)) ≠ 0 := by
    have heq : evalZeroVar a01V (rename (lowerInitSub 0) (topASub Q)) =
        rename (lowerInitSub 0) (evalZeroVar (w3Sub 0) (topASub Q)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a01V 0 ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 0) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases h0 : u = w3Sub 0
        · subst h0; rw [show lowerInitSub 0 (w3Sub 0) = a01V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ h0 (lowerInitSub_injective 0 (he.trans (by decide)))), update_of_ne h0]; rfl
      rw [harg, sub_self]
    rw [heq]; exact hren 0 _ d.hA_y0_ne
  have hAL4_14 : evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) ≠ 0 := by
    have heq : evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) =
        rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) (topASub Q)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases h1 : u = w3Sub 1
        · subst h1; rw [show lowerInitSub 4 (w3Sub 1) = a14V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ h1 (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne h1]; rfl
      rw [harg, sub_self]
    rw [heq]; exact hren 4 _ hA_y1_ne
  have hBL4_14 : evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) ≠ 0 := by
    have heq : evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) =
        rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) d.Bhat) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases h1 : u = w3Sub 1
        · subst h1; rw [show lowerInitSub 4 (w3Sub 1) = a14V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ h1 (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne h1]; rfl
      rw [harg, sub_self]
    rw [heq]; exact hren 4 _ d.hBhat_y1_ne
  have hnumBU1_ne : evalZeroVar a14V (numU01 (Q := Q) 1 Bstar) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) hBstar_ne hBstar_deg hBstar_not.1 hBstar_not.2.1 hBstar_not.2.2
      (S₀ := {a14V}) (fun w hw ↦ Or.inr (Or.inl (Finset.mem_singleton.mp hw)))
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have hupd : update a₀ a14V 0 = a₀ := by rw [← ha₀ a14V (Finset.mem_singleton_self _), update_eq_self]
    rw [map_zero, eval_evalZeroVar, hupd] at this; exact hne this
  have hnot01_U1 : a01V ∉ (numU01 (Q := Q) 1 Bstar).vars := by
    have hnot_u1 (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2) :
        a01V ∉ (rename (upperInitMap 1) R).vars := fun hm ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
      have h1 := upperInitMap_012_bit_self 1 u (hR u hu)
      have h2 : a01V.1 1 = false := by decide
      rw [heq, h2] at h1; exact Bool.false_ne_true h1
    have hB_le2 (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Bstar.vars) (h1 : w3Sub 1 ∉ R.vars) (h2 : w3Sub 2 ∉ R.vars) :
        ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · exact hBstar_not.2.1 (hRs hu)
      · exact h1 hu
      · exact h2 hu
      · exact hBstar_not.2.2 (hRs hu)
    intro hm; dsimp only [numU01] at hm
    rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h123 | h4
    · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h123) with h12 | h3
      · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h12) with h1 | h2
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
            (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnot01_Lm 2 (Or.inl rfl) _) (hnot01_Lm 3 (Or.inr (Or.inl rfl)) _))
            (hnot_u1 _ (hB_le2 _ ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _)) (notMem_vars_evalZeroVar _ _) (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ h))))
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
            (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnot01_Lm 2 (Or.inl rfl) _) (hnot01_Lm 3 (Or.inr (Or.inl rfl)) _))
            (hnot_u1 _ (hB_le2 _ ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hBstar_deg _))) (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ h))))
      · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h3)).elim
          (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnot01_Lm 2 (Or.inl rfl) _) (hnot01_Lm 3 (Or.inr (Or.inl rfl)) _))
          (hnot_u1 _ (hB_le2 _ ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _)) (notMem_vars_evalZeroVar _ _) (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hBstar_deg _) (vars_evalZeroVar_subset _ _ h))))
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h4)).elim
        (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnot01_Lm 2 (Or.inl rfl) _) (hnot01_Lm 3 (Or.inr (Or.inl rfl)) _))
        (hnot_u1 _ (hB_le2 _ ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _)) (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hBstar_deg _))) (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hBstar_deg _) (vars_pderiv_sub _ _ h))))
  -- Build guard `G4B1` on `{a14V = 0}`:
  let G4B1 : MvPolynomial (InitialVertex 4) K :=
    evalZeroVar a01V (rename (lowerInitSub 0) (topASub Q)) *
    evalZeroVar a01V (evalZeroVar a14V (rename (lowerInitSub 1) (topASub Q))) *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) *
    rename (lowerInitSub 0) Bstar * rename (lowerInitSub 1) Bstar *
    evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) *
    evalZeroVar a14V (numU01 (Q := Q) 1 Bstar) *
    X a04V * X a34V * X u5V
  have hG4B1_not14 : a14V ∉ G4B1.vars := by
    have hmul {P₁ P₂ : MvPolynomial (InitialVertex 4) K} (h1 : a14V ∉ P₁.vars) (h2 : a14V ∉ P₂.vars) :
        a14V ∉ (P₁ * P₂).vars := fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    have hX (w : InitialVertex 4) (hw : w ≠ a14V) : a14V ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
      simp [MvPolynomial.vars_X, hw.symm]
    exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
      (fun hm ↦ hnot14_Lm 0 (Or.inl rfl) _ (vars_evalZeroVar_subset _ _ hm))
      (fun hm ↦ notMem_vars_evalZeroVar a14V _ (vars_evalZeroVar_subset _ _ hm)))
      (hnot14_Lm 2 (Or.inr (Or.inl rfl)) _))
      (hnot14_Lm 3 (Or.inr (Or.inr rfl)) _))
      (notMem_vars_evalZeroVar _ _))
      (hnot14_Lm 0 (Or.inl rfl) _))
      (hnot14_L1 _ hBstar_not.2.2))
      (notMem_vars_evalZeroVar _ _))
      (notMem_vars_evalZeroVar _ _))
      (hX a04V (by decide))) (hX a34V (by decide))) (hX u5V (by decide))
  have hG4B1_ne : G4B1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hAL0_01 hA1_01_14_ne)
        (hren 2 _ hA_ne)) (hren 3 _ hA_ne)) hAL4_14)
        (hren 0 _ hBstar_ne)) (hren 1 _ hBstar_ne)) hBL4_14) hnumBU1_ne)
      (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _)
  have hG4B1_ex : ∃ a : InitialData 4 K, (∀ w ∈ ({a14V} : Finset (InitialVertex 4)), a w = 0) ∧ eval a G4B1 ≠ 0 := by
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG4B1_ne
    exact ⟨update a₀ a14V 0, fun w hw ↦ by rw [Finset.mem_singleton.mp hw, update_self],
      by rwa [eval_update_of_notMem hG4B1_not14]⟩
  apply hA11_ne
  refine eq_zero_of_eval_upperProf_zero_V12 d (Or.inl rfl) hA11_deg hA11_w12 hA11_y0 hA11_y3
    (S₀ := {a14V}) (fun w hw ↦ Or.inr (Or.inl (Finset.mem_singleton.mp hw))) hG4B1_ex fun a haS0 haG ↦ ?_
  have ha14 : a a14V = 0 := haS0 a14V (Finset.mem_singleton_self _)
  have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
  dsimp only [G4B1] at haG
  simp only [map_mul, eval_X] at haG
  have hu5 := right_ne_zero_of_mul haG; have h11 := left_ne_zero_of_mul haG
  have ha34 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
  have ha04 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
  have hBU1_num := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
  have hBL4 := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
  have hBL1 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
  have hBL0 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
  have hAL4 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
  have hAL3 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
  have hAL2 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
  have hAL1_0 := right_ne_zero_of_mul h2
  have hAL0_0 := left_ne_zero_of_mul h2
  rw [eval_evalZeroVar, hupd14] at hBU1_num
  rw [eval_evalZeroVar, hupd14, eval_rename] at hBL4 hAL4
  rw [eval_rename] at hBL1 hBL0 hAL3 hAL2
  -- Vary `t := a a01V`! Look: at `at_ t := update a a01V t`, `U_0'|_{a14=0}`, `z_4`, `B*(L_0')`, `B*(L_1')`, `B*(U_1')` are ALL constant in `t`!
  let at_ (t : K) : InitialData 4 K := update a a01V t
  have hat_L234 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (t : K) : at_ t ∘ lowerInitSub m = a ∘ lowerInitSub m :=
    funext fun u ↦ update_of_ne (a01_not_L234 m hm u) _ _
  have hat_U0_eq (t : K) : upperProf Q (at_ t) 0 = upperProf Q a 0 := by
    funext u
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 0 u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [at_]; rw [update_of_ne]; intro heq
      have h1 := upperInitMap_012_bit_self 0 u hw
      have h2' : a01V.1 0 = false := by decide
      rw [(upperInitMap_val_of_le2 0 u hw).trans heq, h2'] at h1; exact Bool.false_ne_true h1
    · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
      rcases hmem with rfl | rfl | rfl | rfl
      · rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          (lowerZ_eq_4_0 d (at_ t)).2.1, (lowerZ_eq_4_0 d a).2.1]
        have h14t : at_ t a14V = 0 := by dsimp only [at_]; rw [update_of_ne (by decide), ha14]
        rw [h14t, ha14, mul_zero, zero_mul, neg_zero, zero_div, mul_zero, zero_mul, neg_zero, zero_div]
      · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 2 (Or.inl rfl) t]
      · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 3 (Or.inr (Or.inl rfl)) t]
      · rw [show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t]
  -- Define univariate polynomials `pA0_t`, `pA1_t` in `t := a a01V`:
  let pA0_t : Polynomial K := polyInVar a01V a (rename (lowerInitSub 0) (topASub Q))
  let pA1_t : Polynomial K := polyInVar a01V a (rename (lowerInitSub 1) (topASub Q))
  have hpA0_0 : pA0_t.eval 0 ≠ 0 := by
    dsimp only [pA0_t]; rw [eval_polyInVar]; rwa [eval_evalZeroVar] at hAL0_0
  have hpA1_0 : pA1_t.eval 0 ≠ 0 := by
    dsimp only [pA1_t]; rw [eval_polyInVar]
    rw [eval_evalZeroVar, eval_evalZeroVar, Function.update_comm (by decide : a01V ≠ a14V), hupd14] at hAL1_0
    exact hAL1_0
  -- Polynomial identity in `t`: `eval (upperProf Q a 0) Atilde * pA1_t - X * C (a u5V * B*(L_1') * z_4 * A11(U_0')) = 0`!
  let p44 : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a 0) (pderiv w12Sub (topASub Q))) * pA1_t -
      Polynomial.X * Polynomial.C (a u5V * MvPolynomial.eval (a ∘ lowerInitSub 1) Bstar * lowerZ Q id a 4 * MvPolynomial.eval (upperProf Q a 0) A11)
  have hp44_zero : p44 = 0 := by
    refine poly_eq_zero_of_eval_zero_outside _ (Polynomial.X * pA0_t * pA1_t)
      (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero (fun h0 ↦ hpA0_0 (by rw [h0, Polynomial.eval_zero])))
        (fun h0 ↦ hpA1_0 (by rw [h0, Polynomial.eval_zero]))) fun t ht ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_X, pA0_t, pA1_t, eval_polyInVar, eval_rename] at ht
    have ht0 := left_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hA0t := right_ne_zero_of_mul (left_ne_zero_of_mul ht)
    have hA1t := right_ne_zero_of_mul ht
    have hAt : ∀ m : Fin 5, eval (at_ t ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hA0t
      · exact hA1t
      · rw [hat_L234 2 (Or.inl rfl) t]; exact hAL2
      · rw [hat_L234 3 (Or.inr (Or.inl rfl)) t]; exact hAL3
      · rw [hat_L234 4 (Or.inr (Or.inr rfl)) t]; exact hAL4
    have hBL0t : eval (at_ t ∘ lowerInitSub 0) Bstar = eval (a ∘ lowerInitSub 0) Bstar := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot01_L0 Bstar hBstar_not.2.1) _ _
    have hBL1t : eval (at_ t ∘ lowerInitSub 1) Bstar = eval (a ∘ lowerInitSub 1) Bstar := by
      rw [← eval_rename, ← eval_rename]; exact eval_update_of_notMem (hnot01_L1 Bstar hBstar_not.2.1) _ _
    have hBU1t : eval (upperProf Q (at_ t) 1) Bstar ≠ 0 := by
      intro h0; apply hBU1_num
      rw [← eval_update_of_notMem hnot01_U1 a t,
        eval_numU01 d (Or.inr rfl) hBstar_deg hBstar_not.2.1 hBstar_not.2.2 (at_ t) (hAt 2) (hAt 3), h0, mul_zero]
    have h44 := case4B_eq_4_4 d hBhat_eq hA12_eq ⟨hA11_w12, hA11_y0, hA11_y3⟩ hBstar_not (at_ t)
      (by dsimp only [at_]; rw [update_of_ne (by decide), ha14]) hAt
      (by dsimp only [at_]; rw [update_self]; exact ht0)
      (by dsimp only [at_]; rw [update_of_ne (by decide)]; exact ha04)
      (by dsimp only [at_]; rw [update_of_ne (by decide)]; exact ha34)
      (by dsimp only [at_]; rw [update_of_ne (by decide)]; exact hu5)
      (hBL0t ▸ hBL0) (by rw [hat_L234 4 (Or.inr (Or.inr rfl)) t]; exact hBL4) hBU1t
    have hz4t : lowerZ Q id (at_ t) 4 = lowerZ Q id a 4 := by
      rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, hat_L234 4 (Or.inr (Or.inr rfl)) t]
    rw [hat_U0_eq t, hBL1t, hz4t] at h44
    dsimp only [at_] at h44
    rw [update_self, update_of_ne (by decide : u5V ≠ a01V)] at h44
    simp only [p44, pA1_t, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_polyInVar, eval_rename]
    linear_combination h44
  -- Evaluate `p44 = 0` at `t = 0`: `eval (upperProf Q a 0) Atilde * pA1_t.eval 0 = 0`, so `eval (upperProf Q a 0) Atilde = 0`!
  have hAt0 : eval (upperProf Q a 0) (pderiv w12Sub (topASub Q)) = 0 := by
    have h0 := congrArg (Polynomial.eval 0) hp44_zero
    simp only [p44, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      zero_mul, sub_zero, Polynomial.eval_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hpA1_0
  -- Plug `hAt0` back into `p44 = 0` at `t = 1`: kills `eval (upperProf Q a 0) A11 = 0`!
  have h1 := congrArg (Polynomial.eval 1) hp44_zero
  simp only [p44, hAt0, map_zero, zero_mul, zero_sub, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C, one_mul, neg_eq_zero, Polynomial.eval_zero] at h1
  have hz4_ne : lowerZ Q id a 4 ≠ 0 := by
    rw [(lowerZ_eq_4_0 d a).2.2.2.2]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hBL4)) hAL4
  exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero (mul_ne_zero hu5 hBL1) hz4_ne)

/-- **Step 4B-2 (Exact 4-variable ratio identity):** Under Case 4B (`w₁₂ ∣ Bhat`) and `(4.0)`,
`A = w₁₂ y₀ Ã₁₀ + w₁₂ y₃ Ã₀₁ + y₀ y₃ (A₁₁ + w₁₂ Ã₁₁)` with `Ã₁₀, Ã₀₁, A₁₁, B* ≠ 0` in `K[V₁₂]`,
and `Ã₀₁(U₀'|_{a₁₄=0}) * Ã₁₀(L₁') = A₁₁(U₀'|_{a₁₄=0}) * B*(L₁')`! -/
private theorem case4B_subcase2_cross_U0_L1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q)
    (hB12 : evalZeroVar w12Sub d.Bhat = 0)
    (hA_y1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0) :
    let Bstar := pderiv w12Sub d.Bhat
    let A11 := pderiv (w3Sub 3) (pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q)))
    let At10 := evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub Q)))
    let At01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (pderiv w12Sub (topASub Q)))
    ∀ xBot x3 x0 xM y0 yM wBot w3 : Fin 3 → K,
      eval (mkV12 xBot x3 y0 yM) At01 * eval (mkV12 wBot w3 xBot x3) At10 =
        eval (mkV12 xBot x3 y0 yM) A11 * eval (mkV12 wBot w3 xBot x3) Bstar := by
  classical
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hA00 := case4B_A00_eq_zero d hB12 hA_y1_ne
  obtain ⟨A11', hA12_eq, hA11_w12, hA11_y0, hA11_y3, hA11_deg⟩ := lemma_4_1 d
  -- Identify `A11'` with `pderiv (w3Sub 3) (pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q)))`!
  set A11 := pderiv (w3Sub 3) (pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q)))
  have hA11_eq' : A11 = A11' := by
    have h1 : pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q)) = X (w3Sub 3) * A11' := by
      rw [hA12_eq]
      have hre : X (w3Sub 0) * X (w3Sub 3) * A11' = X (w3Sub 0) * (X (w3Sub 3) * A11') := by ring
      rw [hre, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
          (fun h ↦ (by decide : w3Sub 0 ≠ w3Sub 3) (by simpa [MvPolynomial.vars_X] using h)) hA11_y0),
        mul_zero, zero_add]
    dsimp only [A11]; rw [h1, pderiv_mul', pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hA11_y3, mul_zero, zero_add]
  rw [← hA11_eq'] at hA12_eq hA11_w12 hA11_y0 hA11_y3 hA11_deg
  set Bstar := pderiv w12Sub d.Bhat
  set Atilde := pderiv w12Sub (topASub Q)
  set At10 := evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) Atilde)
  set At01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) Atilde)
  set At11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) Atilde)
  have hBhat_eq : d.Bhat = X w12Sub * Bstar := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub); rwa [hB12, add_zero] at h1
  have hBstar_ne : Bstar ≠ 0 := fun h0 ↦ d.hBhat_ne (by rw [hBhat_eq, h0, mul_zero])
  have hBstar_deg : ∀ u : NonTop4, Bstar.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (d.hBhat_deg u)
  have hBstar_not : w12Sub ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars :=
    ⟨notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub),
     fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm), fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)⟩
  have hAt_deg : ∀ u : NonTop4, Atilde.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  have hAt00 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde) = 0 := by
    dsimp only [Atilde]
    rw [evalZeroVar_pderiv (by decide : w3Sub 3 ≠ w12Sub) (hA_deg w12Sub),
      evalZeroVar_pderiv (by decide : w3Sub 0 ≠ w12Sub) ((degreeOf_evalZeroVar_le (w3Sub 3) w12Sub _).trans (hA_deg w12Sub)),
      hA00, map_zero]
  have hAt_exp : Atilde = X (w3Sub 0) * At10 + X (w3Sub 3) * At01 + X (w3Sub 0) * X (w3Sub 3) * At11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAt_deg (w3Sub 3))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) Atilde).trans (hAt_deg _))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) Atilde).trans (hAt_deg _))
    have hcomm : pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde) = At10 :=
      (evalZeroVar_pderiv (by decide) (hAt_deg (w3Sub 0))).symm
    have hcomm0 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde) = 0 := hAt00
    rw [hcomm0, add_zero, hcomm] at h2
    rw [h2, h3] at h1; dsimp only [At10, At01, At11]; linear_combination h1
  have hA_nf : topASub Q = X w12Sub * X (w3Sub 0) * At10 + X w12Sub * X (w3Sub 3) * At01 +
      X (w3Sub 0) * X (w3Sub 3) * (A11 + X w12Sub * At11) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rw [hA12_eq] at h1; change topASub Q = X w12Sub * Atilde + X (w3Sub 0) * X (w3Sub 3) * A11 at h1
    rw [hAt_exp] at h1; linear_combination h1
  have hAt10_ne : At10 ≠ 0 := by
    intro h0; apply d.hA_y3_ne
    have h1 := congrArg (evalZeroVar (w3Sub 3)) hA_nf
    simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, h0, map_zero,
      mul_zero, zero_mul, add_zero] at h1
    exact h1
  have hAt10_not : w12Sub ∉ At10.vars ∧ w3Sub 0 ∉ At10.vars ∧ w3Sub 3 ∉ At10.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)),
     fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg (w3Sub 0)) (vars_evalZeroVar_subset _ _ hm),
     notMem_vars_evalZeroVar _ _⟩
  have hAt01_not : w12Sub ∉ At01.vars ∧ w3Sub 0 ∉ At01.vars ∧ w3Sub 3 ∉ At01.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)),
     notMem_vars_evalZeroVar _ _,
     fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg (w3Sub 3)) (vars_evalZeroVar_subset _ _ hm)⟩
  -- On `{a14V = 0}`, `eval (a ∘ lowerInitSub 1) (topASub Q) = a a01V * a u5V * eval (a ∘ lowerInitSub 1) At10`,
  -- and `eval (upperProf Q a 0) Atilde = lowerZ Q id a 4 * eval (upperProf Q a 0) At01`!
  -- Plug into `case4B_eq_4_4` and cancel `a a01V * a u5V * lowerZ Q id a 4 ≠ 0`!
  have hren (m : Fin 5) (R : MvPolynomial NonTop4 K) (hR : R ≠ 0) : rename (lowerInitSub m) R ≠ 0 :=
    fun h0 ↦ hR (rename_injective _ (lowerInitSub_injective m) (h0.trans (map_zero _).symm))
  have hA_ne : topASub Q ≠ 0 := (coprime_topABSub_of_topB0 d.hyp).1
  have hAL4_14 : evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) ≠ 0 := by
    have heq : evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) =
        rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) (topASub Q)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases h1 : u = w3Sub 1
        · subst h1; rw [show lowerInitSub 4 (w3Sub 1) = a14V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ h1 (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne h1]; rfl
      rw [harg, sub_self]
    rw [heq]; exact hren 4 _ hA_y1_ne
  have hBL4_14 : evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) ≠ 0 := by
    have heq : evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) =
        rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) d.Bhat) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
      rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
      have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
        funext u; dsimp only [Function.comp_apply]
        by_cases h1 : u = w3Sub 1
        · subst h1; rw [show lowerInitSub 4 (w3Sub 1) = a14V by decide, update_self, update_self]
        · rw [update_of_ne (fun he ↦ h1 (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne h1]; rfl
      rw [harg, sub_self]
    rw [heq]; exact hren 4 _ d.hBhat_y1_ne
  have hnumBU1_ne : evalZeroVar a14V (numU01 (Q := Q) 1 Bstar) ≠ 0 := by
    obtain ⟨a₀, ha₀, hne⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) hBstar_ne hBstar_deg hBstar_not.1 hBstar_not.2.1 hBstar_not.2.2
      (S₀ := {a14V}) (fun w hw ↦ Or.inr (Or.inl (Finset.mem_singleton.mp hw)))
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have hupd : update a₀ a14V 0 = a₀ := by rw [← ha₀ a14V (Finset.mem_singleton_self _), update_eq_self]
    rw [map_zero, eval_evalZeroVar, hupd] at this; exact hne this
  let G0 : MvPolynomial (InitialVertex 4) K :=
    rename (lowerInitSub 0) (topASub Q) * rename (lowerInitSub 1) At10 *
    rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) *
    evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) *
    rename (lowerInitSub 0) Bstar * evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) *
    evalZeroVar a14V (numU01 (Q := Q) 1 Bstar) * X a01V * X a04V * X a34V * X u5V
  have hG0_ne : G0 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hren 0 _ hA_ne) (hren 1 _ hAt10_ne))
        (hren 2 _ hA_ne)) (hren 3 _ hA_ne)) hAL4_14) (hren 0 _ hBstar_ne)) hBL4_14) hnumBU1_ne)
      (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _)
  have hG0_not14 : a14V ∉ G0.vars := by
    have hmul {P₁ P₂ : MvPolynomial (InitialVertex 4) K} (h1 : a14V ∉ P₁.vars) (h2 : a14V ∉ P₂.vars) :
        a14V ∉ (P₁ * P₂).vars := fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
    have hnotL (m : Fin 5) (hm : m = 0 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
        a14V ∉ (rename (lowerInitSub m) R).vars := fun h ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h); exact a14_not_L023 m hm u heq
    have hnotL1 : a14V ∉ (rename (lowerInitSub 1) At10).vars := fun h ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact hAt10_not.2.2 ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
    have hX (w : InitialVertex 4) (hw : w ≠ a14V) : a14V ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
      simp [MvPolynomial.vars_X, hw.symm]
    exact hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul (hmul
      (hnotL 0 (Or.inl rfl) _) hnotL1) (hnotL 2 (Or.inr (Or.inl rfl)) _)) (hnotL 3 (Or.inr (Or.inr rfl)) _))
      (notMem_vars_evalZeroVar _ _)) (hnotL 0 (Or.inl rfl) _)) (notMem_vars_evalZeroVar _ _))
      (notMem_vars_evalZeroVar _ _)) (hX a01V (by decide))) (hX a04V (by decide)))
      (hX a34V (by decide))) (hX u5V (by decide))
  -- For any `a` with `eval a G0 ≠ 0`, at `a0 := update a a14V 0`:
  -- `eval (upperProf Q a0 0) At01 * eval (a0 ∘ lowerInitSub 1) At10 = eval (upperProf Q a0 0) A11 * eval (a0 ∘ lowerInitSub 1) Bstar`!
  have hvan_G0 (a : InitialData 4 K) (haG : eval a G0 ≠ 0) :
      eval (upperProf Q (update a a14V 0) 0) At01 * eval (a ∘ lowerInitSub 1) At10 =
        eval (upperProf Q (update a a14V 0) 0) A11 * eval (a ∘ lowerInitSub 1) Bstar := by
    let a0 := update a a14V 0
    have ha14 : a0 a14V = 0 := update_self _ _ _
    have hupd14 : update a0 a14V 0 = a0 := by rw [← ha14, update_eq_self]
    have haG0 : eval a0 G0 ≠ 0 := by rwa [eval_update_of_notMem hG0_not14]
    dsimp only [G0] at haG0; simp only [map_mul, eval_X] at haG0
    have hu5 := right_ne_zero_of_mul haG0; have h11 := left_ne_zero_of_mul haG0
    have ha34 := right_ne_zero_of_mul h11; have h10 := left_ne_zero_of_mul h11
    have ha04 := right_ne_zero_of_mul h10; have h9 := left_ne_zero_of_mul h10
    have ha01 := right_ne_zero_of_mul h9; have h8 := left_ne_zero_of_mul h9
    have hBU1_num := right_ne_zero_of_mul h8; have h7 := left_ne_zero_of_mul h8
    have hBL4 := right_ne_zero_of_mul h7; have h6 := left_ne_zero_of_mul h7
    have hBL0 := right_ne_zero_of_mul h6; have h5 := left_ne_zero_of_mul h6
    have hAL4 := right_ne_zero_of_mul h5; have h4 := left_ne_zero_of_mul h5
    have hAL3 := right_ne_zero_of_mul h4; have h3 := left_ne_zero_of_mul h4
    have hAL2 := right_ne_zero_of_mul h3; have h2 := left_ne_zero_of_mul h3
    have hAt10_L1 := right_ne_zero_of_mul h2
    have hAL0 := left_ne_zero_of_mul h2
    rw [eval_evalZeroVar, hupd14] at hBU1_num
    rw [eval_evalZeroVar, hupd14, eval_rename] at hBL4 hAL4
    rw [eval_rename] at hBL0 hAL3 hAL2 hAt10_L1 hAL0
    have hAL1_eq : eval (a0 ∘ lowerInitSub 1) (topASub Q) = a0 u5V * a0 a01V * eval (a0 ∘ lowerInitSub 1) At10 := by
      rw [hA_nf]; simp only [map_add, map_mul, eval_X, Function.comp_apply,
        show lowerInitSub 1 w12Sub = u5V by decide, show lowerInitSub 1 (w3Sub 0) = a01V by decide,
        show lowerInitSub 1 (w3Sub 3) = a14V by decide, ha14, mul_zero, zero_mul, add_zero]
    have hA_all : ∀ m : Fin 5, eval (a0 ∘ lowerInitSub m) (topASub Q) ≠ 0 := fun m ↦ by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact hAL0
      · rw [hAL1_eq]; exact mul_ne_zero (mul_ne_zero hu5 ha01) hAt10_L1
      · exact hAL2
      · exact hAL3
      · exact hAL4
    have hBU1 : eval (upperProf Q a0 1) Bstar ≠ 0 := fun h0 ↦ hBU1_num (by
      rw [eval_numU01 d (Or.inr rfl) hBstar_deg hBstar_not.2.1 hBstar_not.2.2 a0 hAL2 hAL3, h0, mul_zero])
    have h44 := case4B_eq_4_4 d hBhat_eq hA12_eq ⟨hA11_w12, hA11_y0, hA11_y3⟩ hBstar_not a0 ha14
      hA_all ha01 ha04 ha34 hu5 hBL0 hBL4 hBU1
    have hAt_U0 : eval (upperProf Q a0 0) (pderiv w12Sub (topASub Q)) =
        lowerZ Q id a0 4 * eval (upperProf Q a0 0) At01 := by
      have hy0 : upperProf Q a0 0 (w3Sub 0) = 0 := by
        rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q a0 (by decide), (lowerZ_eq_4_0 d a0).2.1,
          ha14, mul_zero, zero_mul, neg_zero, zero_div]
      have hy3 : upperProf Q a0 0 (w3Sub 3) = lowerZ Q id a0 4 := by
        rw [show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot Q a0 (by decide)]
      change eval (upperProf Q a0 0) Atilde = _
      conv_lhs => rw [hAt_exp]
      simp only [map_add, map_mul, eval_X, hy0, hy3, zero_mul, zero_add, add_zero]
    rw [hAt_U0, hAL1_eq] at h44
    have hz4_ne : lowerZ Q id a0 4 ≠ 0 := by
      rw [(lowerZ_eq_4_0 d a0).2.2.2.2]
      exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hBL4)) hAL4
    have heq_a0 : eval (upperProf Q a0 0) At01 * eval (a0 ∘ lowerInitSub 1) At10 =
        eval (upperProf Q a0 0) A11 * eval (a0 ∘ lowerInitSub 1) Bstar :=
      sub_eq_zero.mp ((mul_eq_zero.mp (show
        (a0 a01V * a0 u5V * lowerZ Q id a0 4) *
          (eval (upperProf Q a0 0) At01 * eval (a0 ∘ lowerInitSub 1) At10 -
            eval (upperProf Q a0 0) A11 * eval (a0 ∘ lowerInitSub 1) Bstar) = 0 by linear_combination h44)).resolve_left
        (mul_ne_zero (mul_ne_zero ha01 hu5) hz4_ne))
    have hL1_eq (R : MvPolynomial NonTop4 K) (hR : w3Sub 3 ∉ R.vars) :
        eval (a0 ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R := by
      rw [← eval_rename, ← eval_rename]; refine eval_update_of_notMem (fun h ↦ ?_) _ _
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ h)
      exact hR ((lowerInitSub_injective 1 (heq.trans (by decide : a14V = lowerInitSub 1 (w3Sub 3)))) ▸ hu)
    rwa [hL1_eq At10 hAt10_not.2.2, hL1_eq Bstar hBstar_not.2.2] at heq_a0
  -- Peel `z_2 = w3Sub 1` (via `edgeY5 0 2`) and `z_3 = w3Sub 2` (via `edgeY5 0 3`)!
  -- Notice BOTH `edgeY5 0 2` and `edgeY5 0 3` are absent from `L_1'` and `U_0'^{\le 2}`, so `eval (a ∘ lowerInitSub 1) At10`
  -- and `eval (a ∘ lowerInitSub 1) Bstar` are CONSTANT during peeling!
  -- Package as a 1-var polynomial on `NonTop4 ⊕ Unit` or simply peel slot `w3Sub 1` then `w3Sub 2` on `U_0'` directly!
  have hpeel12 : ∃ G₂ : MvPolynomial (InitialVertex 4) K, G₂ ≠ 0 ∧
      ∀ a : InitialData 4 K, eval a G₂ ≠ 0 → ∀ z₁ z₂ : K,
        eval (update (update (upperProf Q (update a a14V 0) 0) (w3Sub 1) z₁) (w3Sub 2) z₂) At01 *
          eval (a ∘ lowerInitSub 1) At10 =
        eval (update (update (upperProf Q (update a a14V 0) 0) (w3Sub 1) z₁) (w3Sub 2) z₂) A11 *
          eval (a ∘ lowerInitSub 1) Bstar := by
    have hW2 : rename (id ∘ lowerInitSub 2) (wronskianSub Q (upSlot 2 0)) ≠ 0 := fun h0 ↦
      wronskianSub_ne_zero_of_topB0 d.hyp _ (rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
    have hW3 : rename (id ∘ lowerInitSub 3) (wronskianSub Q (upSlot 3 0)) ≠ 0 := fun h0 ↦
      wronskianSub_ne_zero_of_topB0 d.hyp _ (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
    -- Use `peel_mobius_slot` on `Target := X (w3Sub 0) * At01 - X (w3Sub 3) * A11`, putting `At10(L_1')` in `w3Sub 0` and `B*(L_1')` in `w3Sub 3`!
    -- WHOA!! `At01` and `A11` are BOTH independent of `{w3Sub 0, w3Sub 3}`, so `w3Sub 0` and `w3Sub 3` are FREE slots for the two constants!!
    let Target : MvPolynomial NonTop4 K := X (w3Sub 0) * At01 - X (w3Sub 3) * A11
    have hev_T (g : NonTop4 → K) (c1 c2 : K) :
        eval (update (update g (w3Sub 0) c1) (w3Sub 3) c2) Target =
          c1 * eval g At01 - c2 * eval g A11 := by
      dsimp only [Target]; rw [map_sub, map_mul, map_mul, eval_X, eval_X,
        update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3), update_self, update_self,
        eval_update_of_notMem hAt01_not.2.2, eval_update_of_notMem hAt01_not.2.1,
        eval_update_of_notMem hA11_y3, eval_update_of_notMem hA11_y0]
    let Phi0 (a : InitialData 4 K) : NonTop4 → K :=
      update (update (upperProf Q (update a a14V 0) 0) (w3Sub 0) (eval (a ∘ lowerInitSub 1) At10))
        (w3Sub 3) (eval (a ∘ lowerInitSub 1) Bstar)
    obtain ⟨G₁, hG₁_ne, hG₁⟩ := peel_mobius_slot (α := Unit) (φ := id) (k := 2)
      (e := edgeY5 0 2 (by decide)) (s := upSlot 2 0) (u_slot := w3Sub 1) (Target := Target) (G := G0)
      hMA edgeY5_0_23_disjoint.2.2.2.1 hW2 hG0_ne (fun _ a ↦ Phi0 a)
      (fun _ a t _ ↦ by
        dsimp only [Phi0]
        have hL1 : update a (edgeY5 0 2 (by decide)) t ∘ lowerInitSub 1 = a ∘ lowerInitSub 1 :=
          funext fun u ↦ update_of_ne (edgeY5_0_23_disjoint.2.1 u).1 _ _
        have hL2 : update (update a a14V 0) (edgeY5 0 2 (by decide)) t ∘ lowerInitSub 2 =
            update a (edgeY5 0 2 (by decide)) t ∘ lowerInitSub 2 := by
          funext u; dsimp only [Function.comp_apply]
          by_cases hu : lowerInitSub 2 u = edgeY5 0 2 (by decide)
          · rw [hu, update_self, update_self]
          · rw [update_of_ne hu, update_of_ne hu, update_of_ne (a14_not_L023 2 (Or.inr (Or.inl rfl)) u)]
        rw [hL1, Function.update_comm edgeY5_0_23_disjoint.1.1,
          upperProf_update_edgeY5 hMA (r := 0) (k := 2) (by decide) (update a a14V 0) t,
          show upSlot 0 2 = w3Sub 1 by decide, Function.comp_id,
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL2,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 0),
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 3)])
      (fun a ha _ ↦ by dsimp only [Phi0]; rw [hev_T]; linear_combination hvan_G0 a ha)
    obtain ⟨G₂, hG₂_ne, hG₂⟩ := peel_mobius_slot (α := K) (φ := id) (k := 3)
      (e := edgeY5 0 3 (by decide)) (s := upSlot 3 0) (u_slot := w3Sub 2) (Target := Target) (G := G₁)
      hMA edgeY5_0_23_disjoint.2.2.2.2 hW3 hG₁_ne (fun z₁ a ↦ update (Phi0 a) (w3Sub 1) z₁)
      (fun z₁ a t _ ↦ by
        dsimp only [Phi0]
        have hL1 : update a (edgeY5 0 3 (by decide)) t ∘ lowerInitSub 1 = a ∘ lowerInitSub 1 :=
          funext fun u ↦ update_of_ne (edgeY5_0_23_disjoint.2.1 u).2 _ _
        have hL3 : update (update a a14V 0) (edgeY5 0 3 (by decide)) t ∘ lowerInitSub 3 =
            update a (edgeY5 0 3 (by decide)) t ∘ lowerInitSub 3 := by
          funext u; dsimp only [Function.comp_apply]
          by_cases hu : lowerInitSub 3 u = edgeY5 0 3 (by decide)
          · rw [hu, update_self, update_self]
          · rw [update_of_ne hu, update_of_ne hu, update_of_ne (a14_not_L023 3 (Or.inr (Or.inr rfl)) u)]
        rw [hL1, Function.update_comm edgeY5_0_23_disjoint.1.2,
          upperProf_update_edgeY5 hMA (r := 0) (k := 3) (by decide) (update a a14V 0) t,
          show upSlot 0 3 = w3Sub 2 by decide, Function.comp_id,
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL3,
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 0),
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 1)])
      (fun a ha z₁ ↦ hG₁ a ha () z₁)
    refine ⟨G₂, hG₂_ne, fun a ha z₁ z₂ ↦ ?_⟩
    have h0 := hG₂ a ha z₁ z₂
    dsimp only [Phi0] at h0
    rw [Function.update_comm (by decide : w3Sub 3 ≠ w3Sub 1),
      Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 1),
      Function.update_comm (by decide : w3Sub 3 ≠ w3Sub 2),
      Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 2), hev_T] at h0
    linear_combination h0
  obtain ⟨G₂, hG₂_ne, hG₂⟩ := hpeel12
  -- Now `hG₂` is a polynomial identity in ALL 26 initial variables `a` plus `(z₁, z₂) ∈ K²`!
  -- By Zariski density (`eq_zero_of_eval_eq_zero_on_nonzero_locus` on `G₂`), it holds for EVERY `a : InitialData 4 K` and `z₁, z₂ : K`!
  have hpoly_all (a : InitialData 4 K) (z₁ z₂ : K) :
      eval (update (update (a ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) At01 *
        eval (a ∘ lowerInitSub 1) At10 =
      eval (update (update (a ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) A11 *
        eval (a ∘ lowerInitSub 1) Bstar := by
    let P (z₁ z₂ : K) : MvPolynomial (InitialVertex 4) K :=
      rename (upperInitMap 0) (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 1) z₁ At01)) *
        rename (lowerInitSub 1) At10 -
      rename (upperInitMap 0) (evalOneVar (w3Sub 2) z₂ (evalOneVar (w3Sub 1) z₁ A11)) *
        rename (lowerInitSub 1) Bstar
    have hP_ev (b : InitialData 4 K) :
        eval b (P z₁ z₂) =
          eval (update (update (b ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) At01 *
            eval (b ∘ lowerInitSub 1) At10 -
          eval (update (update (b ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) A11 *
            eval (b ∘ lowerInitSub 1) Bstar := by
      dsimp only [P]
      rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
        eval_evalOneVar, eval_evalOneVar, eval_evalOneVar, eval_evalOneVar,
        Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 1)]
    have hP0 : P z₁ z₂ = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG₂_ne fun b hb ↦ ?_
      rw [hP_ev b]
      have harg (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
          eval (update (update (b ∘ upperInitMap 0) (w3Sub 1) z₁) (w3Sub 2) z₂) R =
          eval (update (update (upperProf Q (update b a14V 0) 0) (w3Sub 1) z₁) (w3Sub 2) z₂) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hu2 : u = w3Sub 2
        · subst hu2; simp
        · by_cases hu1 : u = w3Sub 1
          · subst hu1; simp [hu2]
          · rw [update_of_ne hu2, update_of_ne hu1, update_of_ne hu2, update_of_ne hu1]
            have hw : Cube.weight u.1 ≤ 2 := by
              by_contra hgt
              have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
              have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
              rcases hmem with rfl | rfl | rfl | rfl
              · exact h0 hu
              · exact hu1 rfl
              · exact hu2 rfl
              · exact h3 hu
            have hlt := upperInitMap_weight_lt4 0 u hw
            rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 0 u hw]
            have hne14 : (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ a14V := fun heq ↦ h12 (by
              have hu' : upperInitMap 0 u = a14V := (upperInitMap_val_of_le2 0 u hw).trans heq
              exact (upperInitMap_inj_on_le2 0 u w12Sub hw (by decide) (hu'.trans (by decide : a14V = upperInitMap 0 w12Sub))) ▸ hu)
            rw [update_of_ne hne14]
      rw [harg At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
        harg A11 hA11_w12 hA11_y0 hA11_y3]
      exact sub_eq_zero.mpr (hG₂ b hb z₁ z₂)
    exact sub_eq_zero.mp (by rw [← hP_ev a, hP0, map_zero])
  -- Finally, for ANY 8 triples `(xBot, x3, x0, xM, y0, yM, wBot, w3)`, pick `a : InitialData 4 K` realizing
  -- `(xBot, x3, y0, yM)` on `U₀'` and `(wBot, w3, xBot, x3)` on `L₁'`!
  dsimp only
  intro xBot x3 _x0 _xM y0 yM wBot w3
  let v16 : Fin 16 → InitialVertex 4 :=
    ![upperInitMap 0 (tupleBot 0), upperInitMap 0 (tupleBot 1), upperInitMap 0 (tupleBot 2),
      upperInitMap 0 (tuple3 0),   upperInitMap 0 (tuple3 1),   upperInitMap 0 (tuple3 2),
      upperInitMap 0 (tuple0 0),   upperInitMap 0 (tuple0 1),   upperInitMap 0 (tuple0 2),
      upperInitMap 0 (tupleM 0),
      lowerInitSub 1 (tupleBot 0), lowerInitSub 1 (tupleBot 1), lowerInitSub 1 (tupleBot 2),
      lowerInitSub 1 (tuple3 0),   lowerInitSub 1 (tuple3 1),   lowerInitSub 1 (tuple3 2)]
  have h16_inj : Function.Injective v16 := by decide
  let vals16 : Fin 16 → K :=
    ![xBot 0, xBot 1, xBot 2, x3 0, x3 1, x3 2, y0 0, y0 1, y0 2, yM 0,
      wBot 0, wBot 1, wBot 2, w3 0, w3 1, w3 2]
  let a : InitialData 4 K := fun w ↦ if h : ∃ j : Fin 16, v16 j = w then vals16 h.choose else 0
  have ha_v16 (j : Fin 16) : a (v16 j) = vals16 j := by
    have hex : ∃ k : Fin 16, v16 k = v16 j := ⟨j, rfl⟩
    dsimp only [a]; rw [dif_pos hex, h16_inj hex.choose_spec]
  have hU0_eq (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
      eval (update (update (a ∘ upperInitMap 0) (w3Sub 1) (yM 2)) (w3Sub 2) (yM 1)) R =
        eval (mkV12 xBot x3 y0 yM) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    obtain ⟨⟨b, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
    fin_cases b
    · dsimp only [v12Tuple]; rw [mkV12_tupleBot]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 0
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 1
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 2
    · dsimp only [v12Tuple]; rw [mkV12_tuple3]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 3
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 4
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 5
    · dsimp only [v12Tuple]; rw [mkV12_tuple0]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 6
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 7
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 8
    · dsimp only [v12Tuple]; rw [mkV12_tupleM]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide), update_of_ne (by decide), Function.comp_apply]; exact ha_v16 9
      · change update (update (a ∘ upperInitMap 0) (w3Sub 1) (yM 2)) (w3Sub 2) (yM 1) (w3Sub 2) = yM 1
        exact update_self _ _ _
      · change update (update (a ∘ upperInitMap 0) (w3Sub 1) (yM 2)) (w3Sub 2) (yM 1) (w3Sub 1) = yM 2
        rw [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), update_self]
  have hL1_eq (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
      eval (a ∘ lowerInitSub 1) R = eval (mkV12 wBot w3 xBot x3) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    obtain ⟨⟨b, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
    fin_cases b
    · dsimp only [v12Tuple]; rw [mkV12_tupleBot, Function.comp_apply]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ha_v16 10
      · exact ha_v16 11
      · exact ha_v16 12
    · dsimp only [v12Tuple]; rw [mkV12_tuple3, Function.comp_apply]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ha_v16 13
      · exact ha_v16 14
      · exact ha_v16 15
    · dsimp only [v12Tuple]; rw [mkV12_tuple0, Function.comp_apply, ← upper0_tupleBot_eq_lower1_tuple0 i]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ha_v16 0
      · exact ha_v16 1
      · exact ha_v16 2
    · dsimp only [v12Tuple]; rw [mkV12_tupleM, Function.comp_apply, ← upper0_tuple3_eq_lower1_tupleM i]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact ha_v16 3
      · exact ha_v16 4
      · exact ha_v16 5
  have hmain := hpoly_all a (yM 2) (yM 1)
  rwa [hU0_eq At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
    hU0_eq A11 hA11_w12 hA11_y0 hA11_y3,
    hL1_eq At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2,
    hL1_eq Bstar hBstar_not.1 hBstar_not.2.1 hBstar_not.2.2] at hmain

/-- **Bundled `(4B-rat)` Normal Form for Case 4B (Subcase 4B-2):**
`A = w₁₂ y₀ Ã₁₀ + w₁₂ y₃ Ã₀₁ + y₀ y₃ (A₁₁ + w₁₂ Ã₁₁)` and `Bhat = w₁₂ B*`, with
`k, k' ∈ Kˣ` and coprime multiaffine `p, q : MvPolynomial (Fin 3) K` (`y, z ∤ q`) satisfying
the three exact polynomial ratio equations `(4B-rat)`. -/
structure Case4BData (Q : MvPolynomial (Vertex 4) K) extends TopB0Data Q where
  Bstar : MvPolynomial NonTop4 K
  A11   : MvPolynomial NonTop4 K
  At10  : MvPolynomial NonTop4 K
  At01  : MvPolynomial NonTop4 K
  At11  : MvPolynomial NonTop4 K
  hBhat_eq : Bhat = X w12Sub * Bstar
  hA_nf : topASub Q = X w12Sub * X (w3Sub 0) * At10 + X w12Sub * X (w3Sub 3) * At01 +
    X (w3Sub 0) * X (w3Sub 3) * (A11 + X w12Sub * At11)
  hBstar_ne : Bstar ≠ 0
  hA11_ne   : A11 ≠ 0
  hAt10_ne  : At10 ≠ 0
  hAt01_ne  : At01 ≠ 0
  hBstar_not : w12Sub ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars
  hA11_not   : w12Sub ∉ A11.vars ∧ w3Sub 0 ∉ A11.vars ∧ w3Sub 3 ∉ A11.vars
  hAt10_not  : w12Sub ∉ At10.vars ∧ w3Sub 0 ∉ At10.vars ∧ w3Sub 3 ∉ At10.vars
  hAt01_not  : w12Sub ∉ At01.vars ∧ w3Sub 0 ∉ At01.vars ∧ w3Sub 3 ∉ At01.vars
  hAt11_not  : w12Sub ∉ At11.vars ∧ w3Sub 0 ∉ At11.vars ∧ w3Sub 3 ∉ At11.vars
  hBstar_deg : ∀ u : NonTop4, Bstar.degreeOf u ≤ 1
  hA11_deg   : ∀ u : NonTop4, A11.degreeOf u ≤ 1
  hAt10_deg  : ∀ u : NonTop4, At10.degreeOf u ≤ 1
  hAt01_deg  : ∀ u : NonTop4, At01.degreeOf u ≤ 1
  hAt11_deg  : ∀ u : NonTop4, At11.degreeOf u ≤ 1
  k  : K
  k' : K
  hk_ne  : k ≠ 0
  hk'_ne : k' ≠ 0
  p : MvPolynomial (Fin 3) K
  q : MvPolynomial (Fin 3) K
  hp_ne  : p ≠ 0
  hq_ne  : q ≠ 0
  hrel   : IsRelPrime p q
  hp_deg : ∀ i : Fin 3, p.degreeOf i ≤ 1
  hq_deg : ∀ i : Fin 3, q.degreeOf i ≤ 1
  hAt10_rat : C k * At10 * rename tuple0 p * rename tupleM q = Bstar * rename tuple0 q * rename tupleM p
  hAt01_rat : C k' * At01 * rename tuple3 p * rename tupleM q = Bstar * rename tuple3 q * rename tupleM p
  hA11_rat  : C (k * k') * A11 * rename tupleBot p * rename tupleM q = Bstar * rename tupleBot q * rename tupleM p

/-- Reversal of `Case4BData Q`: swaps `k ↔ k'`, `At10 ↔ At01`, and replaces `p, q` by `rename sw3 p, rename sw3 q`! -/
def Case4BData.rev [Infinite K] {Q : MvPolynomial (Vertex 4) K} (c : Case4BData Q) :
    Case4BData (revDirPoly Q) where
  toTopB0Data := c.toTopB0Data.rev
  Bstar := rename revNonTop c.Bstar
  A11   := rename revNonTop c.A11
  At10  := rename revNonTop c.At01
  At01  := rename revNonTop c.At10
  At11  := rename revNonTop c.At11
  hBhat_eq := by
    dsimp only [TopB0Data.rev]
    rw [c.hBhat_eq, map_mul, rename_X, revNonTop_w12Sub]
  hA_nf := by
    rw [topASub_revDirPoly' c.hyp.cand.multiAffine, c.hA_nf]
    simp only [map_add, map_mul, rename_X, revNonTop_w12Sub, revNonTop_w3Sub_0, revNonTop_w3Sub_3]
    ring
  hBstar_ne := fun h0 ↦ c.hBstar_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hA11_ne   := fun h0 ↦ c.hA11_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hAt10_ne  := fun h0 ↦ c.hAt01_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hAt01_ne  := fun h0 ↦ c.hAt10_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
  hBstar_not := ⟨fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hBstar_not.1 ((revNonTop_injective (he.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hBstar_not.2.2 ((revNonTop_injective (he.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hBstar_not.2.1 ((revNonTop_injective (he.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hA11_not := ⟨fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hA11_not.1 ((revNonTop_injective (he.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hA11_not.2.2 ((revNonTop_injective (he.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hA11_not.2.1 ((revNonTop_injective (he.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hAt10_not := ⟨fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt01_not.1 ((revNonTop_injective (he.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt01_not.2.2 ((revNonTop_injective (he.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt01_not.2.1 ((revNonTop_injective (he.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hAt01_not := ⟨fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt10_not.1 ((revNonTop_injective (he.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt10_not.2.2 ((revNonTop_injective (he.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt10_not.2.1 ((revNonTop_injective (he.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hAt11_not := ⟨fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt11_not.1 ((revNonTop_injective (he.trans revNonTop_w12Sub.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt11_not.2.2 ((revNonTop_injective (he.trans revNonTop_w3Sub_3.symm)) ▸ hu),
    fun hm ↦ by obtain ⟨u, hu, he⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact c.hAt11_not.2.1 ((revNonTop_injective (he.trans revNonTop_w3Sub_0.symm)) ▸ hu)⟩
  hBstar_deg := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact c.hBstar_deg _
  hA11_deg   := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact c.hA11_deg _
  hAt10_deg  := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact c.hAt01_deg _
  hAt01_deg  := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact c.hAt10_deg _
  hAt11_deg  := fun u ↦ by rw [← revNonTop_involutive u, degreeOf_rename_of_injective revNonTop_injective]; exact c.hAt11_deg _
  k  := c.k'
  k' := c.k
  hk_ne  := c.hk'_ne
  hk'_ne := c.hk_ne
  p := rename sw3 c.p
  q := rename sw3 c.q
  hp_ne := fun h0 ↦ c.hp_ne (rename_injective _ sw3_injective (h0.trans (map_zero _).symm))
  hq_ne := fun h0 ↦ c.hq_ne (rename_injective _ sw3_injective (h0.trans (map_zero _).symm))
  hrel := fun r hrp hrq ↦ by
    obtain ⟨r0, rfl⟩ : ∃ r0, rename sw3 r0 = r := ⟨rename sw3 r, by
      rw [rename_rename]; have : sw3 ∘ sw3 = id := funext sw3_involutive; rw [this, rename_id]; rfl⟩
    have h1 : r0 ∣ c.p := by
      obtain ⟨s, hs⟩ := hrp
      refine ⟨rename sw3 s, ?_⟩
      have := congrArg (rename sw3) hs
      have hid : sw3 ∘ sw3 = id := funext sw3_involutive
      simpa [map_mul, rename_rename, hid] using this
    have h2 : r0 ∣ c.q := by
      obtain ⟨s, hs⟩ := hrq
      refine ⟨rename sw3 s, ?_⟩
      have := congrArg (rename sw3) hs
      have hid : sw3 ∘ sw3 = id := funext sw3_involutive
      simpa [map_mul, rename_rename, hid] using this
    exact (c.hrel h1 h2).map (rename sw3).toRingHom
  hp_deg := fun i ↦ by rw [← sw3_involutive i, degreeOf_rename_of_injective sw3_injective]; exact c.hp_deg _
  hq_deg := fun i ↦ by rw [← sw3_involutive i, degreeOf_rename_of_injective sw3_injective]; exact c.hq_deg _
  hAt10_rat := by
    have h := congrArg (rename revNonTop) c.hAt01_rat
    simp only [map_mul, rename_C, rename_rename] at h
    have h1 : revNonTop ∘ tuple3 = tuple0 ∘ sw3 := funext revNonTop_tuple3
    have h2 : revNonTop ∘ tupleM = tupleM ∘ sw3 := funext revNonTop_tupleM
    simpa [rename_rename, h1, h2] using h
  hAt01_rat := by
    have h := congrArg (rename revNonTop) c.hAt10_rat
    simp only [map_mul, rename_C, rename_rename] at h
    have h1 : revNonTop ∘ tuple0 = tuple3 ∘ sw3 := funext revNonTop_tuple0
    have h2 : revNonTop ∘ tupleM = tupleM ∘ sw3 := funext revNonTop_tupleM
    simpa [rename_rename, h1, h2] using h
  hA11_rat := by
    have h := congrArg (rename revNonTop) c.hA11_rat
    simp only [map_mul, rename_C, rename_rename] at h
    have h1 : revNonTop ∘ tupleBot = tupleBot ∘ sw3 := funext revNonTop_tupleBot
    have h2 : revNonTop ∘ tupleM = tupleM ∘ sw3 := funext revNonTop_tupleM
    rw [mul_comm c.k' c.k]
    simpa [rename_rename, h1, h2] using h

private theorem notMem_vars_aeval_of_forall {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    {f : σ → MvPolynomial τ K} {w : τ} (hf : ∀ u : σ, w ∉ (f u).vars) (P : MvPolynomial σ K) :
    w ∉ (aeval f P).vars := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
  | mul_X p u ih => rw [map_mul, aeval_X]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih (hf u)

private theorem notMem_vars_aeval_of_notMem [Infinite K] {σ : Type*} [DecidableEq σ] [Fintype σ]
    {f : σ → MvPolynomial σ K} {w : σ}
    (hf : ∀ u : σ, u ≠ w → w ∉ (f u).vars) {P : MvPolynomial σ K} (hw : w ∉ P.vars) :
    w ∉ (aeval f P).vars := by
  have heq : aeval f P = aeval (fun u ↦ if u = w then 0 else f u) P := by
    conv_lhs => rw [← evalZeroVar_eq_self_of_notMem_vars hw]
    generalize P = Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      simp only [map_mul, aeval_X, ih]
      by_cases h : u = w
      · subst h; simp [evalZeroVar]
      · simp [evalZeroVar, h]
  rw [heq]
  refine notMem_vars_aeval_of_forall (fun u ↦ ?_) P
  split_ifs with h
  · simp
  · exact hf u h

set_option maxHeartbeats 800000 in
/-- **Construction of `Case4BData Q` (`(4B-FE) → (4B-rat)`)** from `TopB0Data Q`, `w₁₂ ∣ Bhat`,
and `y₁, y₂ ∤ A` (from `(4.0)`). -/
theorem exists_case4BData [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q)
    (hB12 : evalZeroVar w12Sub d.Bhat = 0)
    (hA_y1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0)
    (hA_y2_ne : evalZeroVar (w3Sub 2) (topASub Q) ≠ 0) :
    Nonempty (Case4BData Q) := by
  classical
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hA00 := case4B_A00_eq_zero d hB12 hA_y1_ne
  obtain ⟨A11', hA12_eq, hA11_w12, hA11_y0, hA11_y3, hA11_deg⟩ := lemma_4_1 d
  set A11 := pderiv (w3Sub 3) (pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q)))
  have hA11_eq' : A11 = A11' := by
    have h1 : pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q)) = X (w3Sub 3) * A11' := by
      rw [hA12_eq]
      have hre : X (w3Sub 0) * X (w3Sub 3) * A11' = X (w3Sub 0) * (X (w3Sub 3) * A11') := by ring
      rw [hre, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
          (fun h ↦ (by decide : w3Sub 0 ≠ w3Sub 3) (by simpa [MvPolynomial.vars_X] using h)) hA11_y0),
        mul_zero, zero_add]
    dsimp only [A11]; rw [h1, pderiv_mul', pderiv_X_self, mul_one,
      MvPolynomial.pderiv_eq_zero_of_notMem_vars hA11_y3, mul_zero, zero_add]
  rw [← hA11_eq'] at hA12_eq hA11_w12 hA11_y0 hA11_y3 hA11_deg
  set Bstar := pderiv w12Sub d.Bhat
  set Atilde := pderiv w12Sub (topASub Q)
  set At10 := evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) Atilde)
  set At01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) Atilde)
  set At11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) Atilde)
  have hBhat_eq : d.Bhat = X w12Sub * Bstar := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub); rwa [hB12, add_zero] at h1
  have hBstar_ne : Bstar ≠ 0 := fun h0 ↦ d.hBhat_ne (by rw [hBhat_eq, h0, mul_zero])
  have hBstar_deg : ∀ u : NonTop4, Bstar.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (d.hBhat_deg u)
  have hBstar_not : w12Sub ∉ Bstar.vars ∧ w3Sub 0 ∉ Bstar.vars ∧ w3Sub 3 ∉ Bstar.vars :=
    ⟨notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub),
     fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm), fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)⟩
  have hA11_ne : A11 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hA12_eq
    have hA_dvd : (X w12Sub : MvPolynomial NonTop4 K) ∣ topASub Q := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub); rw [hA12_eq, add_zero] at h1; exact ⟨_, h1⟩
    have hB_dvd : (X w12Sub : MvPolynomial NonTop4 K) ∣ topBSub Q := by
      rw [d.hBeq, hBhat_eq]; exact ⟨X (w3Sub 0) * X (w3Sub 3) * Bstar, by ring⟩
    exact (irreducible_X_mv (K := K) w12Sub).not_isUnit ((coprime_topABSub_of_topB0 d.hyp).2.2 _ hA_dvd hB_dvd)
  have hAt_deg : ∀ u : NonTop4, Atilde.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (hA_deg u)
  have hAt00 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde) = 0 := by
    dsimp only [Atilde]
    rw [evalZeroVar_pderiv (by decide : w3Sub 3 ≠ w12Sub) (hA_deg w12Sub),
      evalZeroVar_pderiv (by decide : w3Sub 0 ≠ w12Sub) ((degreeOf_evalZeroVar_le (w3Sub 3) w12Sub _).trans (hA_deg w12Sub)),
      hA00, map_zero]
  have hAt_exp : Atilde = X (w3Sub 0) * At10 + X (w3Sub 3) * At01 + X (w3Sub 0) * X (w3Sub 3) * At11 := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAt_deg (w3Sub 3))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) Atilde).trans (hAt_deg _))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) Atilde).trans (hAt_deg _))
    have hcomm : pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) Atilde) = At10 :=
      (evalZeroVar_pderiv (by decide) (hAt_deg (w3Sub 0))).symm
    rw [hAt00, add_zero, hcomm] at h2
    rw [h2, h3] at h1; dsimp only [At10, At01, At11]; linear_combination h1
  have hA_nf : topASub Q = X w12Sub * X (w3Sub 0) * At10 + X w12Sub * X (w3Sub 3) * At01 +
      X (w3Sub 0) * X (w3Sub 3) * (A11 + X w12Sub * At11) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
    rw [hA12_eq] at h1; change topASub Q = X w12Sub * Atilde + X (w3Sub 0) * X (w3Sub 3) * A11 at h1
    rw [hAt_exp] at h1; linear_combination h1
  have hAt10_ne : At10 ≠ 0 := by
    intro h0; apply d.hA_y3_ne
    have h1 := congrArg (evalZeroVar (w3Sub 3)) hA_nf
    simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, h0, map_zero,
      mul_zero, zero_mul, add_zero] at h1
    exact h1
  have hAt01_ne : At01 ≠ 0 := by
    intro h0; apply d.hA_y0_ne
    have h1 := congrArg (evalZeroVar (w3Sub 0)) hA_nf
    simp only [evalZeroVar_add, evalZeroVar_mul, evalZeroVar_X_self, h0, map_zero,
      mul_zero, zero_mul, add_zero, zero_add] at h1
    exact h1
  have hAt10_not : w12Sub ∉ At10.vars ∧ w3Sub 0 ∉ At10.vars ∧ w3Sub 3 ∉ At10.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)),
     fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg (w3Sub 0)) (vars_evalZeroVar_subset _ _ hm),
     notMem_vars_evalZeroVar _ _⟩
  have hAt01_not : w12Sub ∉ At01.vars ∧ w3Sub 0 ∉ At01.vars ∧ w3Sub 3 ∉ At01.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ hm)),
     notMem_vars_evalZeroVar _ _,
     fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg (w3Sub 3)) (vars_evalZeroVar_subset _ _ hm)⟩
  have hAt11_not : w12Sub ∉ At11.vars ∧ w3Sub 0 ∉ At11.vars ∧ w3Sub 3 ∉ At11.vars :=
    ⟨fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm)),
     notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hAt_deg _)),
     fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hAt_deg (w3Sub 3)) (vars_pderiv_sub _ _ hm)⟩
  have hAt10_deg : ∀ u : NonTop4, At10.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ u _).trans ((degreeOf_pderiv_le _ u _).trans (hAt_deg u))
  have hAt01_deg : ∀ u : NonTop4, At01.degreeOf u ≤ 1 := fun u ↦ (degreeOf_evalZeroVar_le _ u _).trans ((degreeOf_pderiv_le _ u _).trans (hAt_deg u))
  have hAt11_deg : ∀ u : NonTop4, At11.degreeOf u ≤ 1 := fun u ↦ (degreeOf_pderiv_le _ u _).trans ((degreeOf_pderiv_le _ u _).trans (hAt_deg u))
  -- Direct cross identity `hcross_d` AND reversed cross identity `hcross_rev`!
  have hcross_d := case4B_subcase2_cross_U0_L1 d hB12 hA_y1_ne
  have hcross_rev : ∀ xBot x3 x0 xM y0 yM wBot w3 : Fin 3 → K,
      eval (mkV12 xBot y0 x0 yM) At10 * eval (mkV12 wBot xBot w3 x0) At01 =
        eval (mkV12 xBot y0 x0 yM) A11 * eval (mkV12 wBot xBot w3 x0) Bstar := by
    have hB12_rev : evalZeroVar w12Sub d.rev.Bhat = 0 := by
      dsimp only [TopB0Data.rev]; rw [evalZeroVar_rename_revNonTop, revNonTop_w12Sub, hB12, map_zero]
    have hAy1_rev : evalZeroVar (w3Sub 1) (topASub (revDirPoly Q)) ≠ 0 := by
      rw [topASub_revDirPoly' hMA, evalZeroVar_rename_revNonTop, revNonTop_w3Sub_1]
      exact fun h0 ↦ hA_y2_ne (rename_injective _ revNonTop_injective (h0.trans (map_zero _).symm))
    have hcr := case4B_subcase2_cross_U0_L1 d.rev hB12_rev hAy1_rev
    -- Translate `d.rev`'s `(Bstar_rev, A11_rev, At10_rev, At01_rev)` back via `rename revNonTop`!
    have hBstar_r : pderiv w12Sub d.rev.Bhat = rename revNonTop Bstar := by
      dsimp only [TopB0Data.rev]; rw [pderiv_rename_revNonTop, revNonTop_w12Sub]
    have hAtilde_r : pderiv w12Sub (topASub (revDirPoly Q)) = rename revNonTop Atilde := by
      rw [topASub_revDirPoly' hMA, pderiv_rename_revNonTop, revNonTop_w12Sub]
    have hA11_r : pderiv (w3Sub 3) (pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub (revDirPoly Q)))) = rename revNonTop A11 := by
      rw [topASub_revDirPoly' hMA, evalZeroVar_rename_revNonTop, revNonTop_w12Sub,
        pderiv_rename_revNonTop, revNonTop_w3Sub_0, pderiv_rename_revNonTop, revNonTop_w3Sub_3]
      congr 1
      dsimp only [A11]; ext m
      have hab : w3Sub 0 ≠ w3Sub 3 := by decide
      simp only [MvPolynomial.coeff_pderiv, add_right_comm m (Finsupp.single (w3Sub 0) 1) (Finsupp.single (w3Sub 3) 1)]
      have h1m : (m + Finsupp.single (w3Sub 0) (1 : ℕ)) (w3Sub 3) = m (w3Sub 3) := by simp [hab.symm]
      have h2m : (m + Finsupp.single (w3Sub 3) (1 : ℕ)) (w3Sub 0) = m (w3Sub 0) := by simp [hab]
      rw [h1m, h2m]; ring
    have hAt10_r : evalZeroVar (w3Sub 3) (pderiv (w3Sub 0) (pderiv w12Sub (topASub (revDirPoly Q)))) = rename revNonTop At01 := by
      rw [hAtilde_r, pderiv_rename_revNonTop, revNonTop_w3Sub_0, evalZeroVar_rename_revNonTop, revNonTop_w3Sub_3]
    have hAt01_r : evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) (pderiv w12Sub (topASub (revDirPoly Q)))) = rename revNonTop At10 := by
      rw [hAtilde_r, pderiv_rename_revNonTop, revNonTop_w3Sub_3, evalZeroVar_rename_revNonTop, revNonTop_w3Sub_0]
    have hmk_rev (a b c e : Fin 3 → K) (R : MvPolynomial NonTop4 K)
        (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
        eval (mkV12 a b c e) (rename revNonTop R) = eval (mkV12 (a ∘ sw3) (c ∘ sw3) (b ∘ sw3) (e ∘ sw3)) R := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
      fin_cases k
      · dsimp only [v12Tuple, Function.comp_apply]; rw [revNonTop_tupleBot, mkV12_tupleBot, mkV12_tupleBot]; rfl
      · dsimp only [v12Tuple, Function.comp_apply]; rw [revNonTop_tuple3, mkV12_tuple0, mkV12_tuple3]; rfl
      · dsimp only [v12Tuple, Function.comp_apply]; rw [revNonTop_tuple0, mkV12_tuple3, mkV12_tuple0]; rfl
      · dsimp only [v12Tuple, Function.comp_apply]; rw [revNonTop_tupleM, mkV12_tupleM, mkV12_tupleM]; rfl
    intro xBot x3 x0 xM y0 yM wBot w3
    have h1 := hcr (xBot ∘ sw3) (x0 ∘ sw3) (x3 ∘ sw3) (xM ∘ sw3) (y0 ∘ sw3) (yM ∘ sw3) (wBot ∘ sw3) (w3 ∘ sw3)
    rw [hAt01_r, hAt10_r, hA11_r, hBstar_r,
      hmk_rev _ _ _ _ At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2,
      hmk_rev _ _ _ _ At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
      hmk_rev _ _ _ _ A11 hA11_w12 hA11_y0 hA11_y3,
      hmk_rev _ _ _ _ Bstar hBstar_not.1 hBstar_not.2.1 hBstar_not.2.2] at h1
    have hsw (f : Fin 3 → K) : (f ∘ sw3) ∘ sw3 = f := funext fun i ↦ congrArg f (sw3_involutive i)
    simpa [hsw] using h1
  -- Pick ONE generic point `aStar : Fin 3 → K` such that at `mkV12 aStar aStar aStar aStar`, ALL FOUR polynomials
  -- `Bstar, A11, At10, At01` are nonzero! (Wait: we can pick a generic 4-tuple `(b*, t3*, t0*, m*)`, OR even simpler:
  -- in `(4B-FE)` we want `a*` to work for ALL 4 slots simultaneously! Wait: `Bstar(a*, a*, a*, a*)` could vanish on the diagonal!
  -- SO DON'T USE THE DIAGONAL `(a*, a*, a*, a*)` — use a NON-DIAGONAL generic point `(b*, s3*, s0*, m*)`!)
  -- WAIT A SECOND!! CHECK THAT!!
  -- We need `eval (mkV12 b* s3* s0* m*) (Bstar * A11 * At10 * At01) ≠ 0` AND `eval (mkV12 s0* m* b* s3*) (Bstar * A11 * At10 * At01) ≠ 0`
  -- AND `eval (mkV12 a* a* ...)`? NO! Look at `hcross_d` and `hcross_rev`:
  -- Define `N1(U, V) := eval (mkV12 U V s0* m*) At01` and `D1(U, V) := eval (mkV12 U V s0* m*) A11`,
  -- and `N2(U, V) := eval (mkV12 U s3* V m*) At10` and `D2(U, V) := eval (mkV12 U s3* V m*) A11`!
  -- Wait: for ANY fixed generic `(b*, s3*, s0*, m*)` where `Bstar * A11 * At10 * At01 ≠ 0` at `mkV12 b* s3* s0* m*`:
  --   1. `N1(U, V) := eval (mkV12 U V s0* m*) At01`, `D1(U, V) := eval (mkV12 U V s0* m*) A11` are NONZERO (nonzero at `(b*, s3*)`!)!
  --   2. `N2(U, V) := eval (mkV12 U s3* V m*) At10`, `D2(U, V) := eval (mkV12 U s3* V m*) A11` are NONZERO (nonzero at `(b*, s0*)`!)!
  --   3. By `hcross_d`: for ALL `(xBot, x3, x0, xM)`:
  --        `At01(xBot, x3, x0, xM) * D1(xBot, x3) = A11(xBot, x3, x0, xM) * N1(xBot, x3)` (plug `wBot=b*, w3=s3*`? Even better:
  --        `hcross_d` at `(xBot, x3, y0=x0, yM=xM, wBot=b*, w3=s3*)` vs `(xBot, x3, y0=s0*, yM=m*, wBot=b*, w3=s3*)` — cancel `At10(b*, s3*, xBot, x3)`!)
  --      AND `B*(xBot, x3, x0, xM) * D1(x0, xM) = At10(xBot, x3, x0, xM) * N1(x0, xM)`!!
  --   4. By `hcross_rev`:
  --        `At10(xBot, x3, x0, xM) * D2(xBot, x0) = A11(xBot, x3, x0, xM) * N2(xBot, x0)`
  --      AND `B*(xBot, x3, x0, xM) * D2(x3, xM) = At01(xBot, x3, x0, xM) * N2(x3, xM)`!!
  --   5. Now pick ONE triple `a* : Fin 3 → K` where `N1(a*, a*), D1(a*, a*), N2(a*, a*), D2(a*, a*)` are ALL nonzero!
  --      Wait: COULD `N1(a, a) = 0` identically on the diagonal `U = V`?!
  --      YES!! What if `N1(U, V)` were `U_0 - V_0`?! Wait: `U_0 - V_0` CAN'T be `k * f(U)/f(V)`!
  --      EVEN BETTER: DON'T SET `U = V` AT ALL!! Pick TWO distinct generic triples `(a*, c*)` where ALL 8 values
  --        `N1(a*, c*), D1(a*, c*), N1(c*, a*), D1(c*, a*), N2(a*, c*), D2(a*, c*), N2(c*, a*), D2(c*, a*)`
  --      are nonzero (which is guaranteed because `N1, D1, N2, D2` are nonzero polynomials on `(Fin 3 → K)²`!!)!
  --      Watch how `(a*, c*)` separates `(4B-FE)` WITHOUT EVER SETTING `U = V`!!
  --      `(4B-FE)`: `ρ₁(T_bot, T_3) * ρ₂(T_3, T_M) = ρ₂(T_bot, T_0) * ρ₁(T_0, T_M)`!
  --        Step A: Set `T_bot = a*, T_0 = c*` (two FREE independent points `(a*, c*)`!):
  --          `ρ₁(a*, T_3) * ρ₂(T_3, T_M) = ρ₂(a*, c*) * ρ₁(c*, T_M)`!
  --        Step B: Set `T_3 = c*, T_M = a*` (WAIT: use `(b*, c*)` for `T_3, T_M` where `T_bot = U, T_0 = V`? Even simpler:
  --          In Step A, set `T_bot = a*, T_0 = a*`? Wait: `ρ₂(a*, a*)` COULD be `0/0` ONLY if `N2(a, a) = 0` or `D2(a, a) = 0`!
  --          Wait: if `N2(U, U) = 0` or `D2(U, U) = 0`, we don't NEED `T_bot = T_0`!!
  --          LOOK AT STEP A WITH `T_bot = a*, T_0 = c*`:
  --            `ρ₂(T_3, T_M) = ρ₂(a*, c*) * ρ₁(c*, T_M) / ρ₁(a*, T_3)`!!
  --          Set `T_3 = c*` in Step A? NO — set `T_M = d*` (a 3rd generic triple `d*`!):
  --            `ρ₁(c*, T_M) / ρ₁(a*, T_M)` is CONSTANT! Proof: plug `T_3 = b*` (any fixed generic `b*`) into Step A:
  --              `ρ₂(b*, T_M) = (ρ₂(a*, c*) / ρ₁(a*, b*)) * ρ₁(c*, T_M)`!
  --            Now plug `(T_bot = a*, T_0 = c*)` AND `(T_bot = a*, T_0 = c*')`? NO, just substitute `ρ₂(U, V) = C₁ * ρ₁(c*, V) / ρ₁(a*, U)`
  --            (from Step A!) DIRECTLY BACK INTO `(4B-FE)` at `T_0 = c*, T_M = d*`!!
  --            CHECK THAT!!
  --            `(4B-FE)` at `(T_bot = U, T_3 = V, T_0 = c*, T_M = d*)`:
  --              `ρ₁(U, V) * ρ₂(V, d*) = ρ₂(U, c*) * ρ₁(c*, d*)`.
  --            Substitute Step A (`ρ₂(V, d*) = ρ₂(a*, c*) * ρ₁(c*, d*) / ρ₁(a*, V)` and `ρ₂(U, c*) = ρ₂(a*, c*) * ρ₁(c*, c*) / ρ₁(a*, U)`?
  --            Wait — replace `c*` in `T_0` by `e*` so `ρ₂(U, e*)` never evaluates on the diagonal!):
  --            `ρ₁(U, V) * [ρ₂(a*, c*) * ρ₁(c*, d*) / ρ₁(a*, V)] = [ρ₂(a*, c*) * ρ₁(c*, e*) / ρ₁(a*, U)] * ρ₁(e*, d*)`!!
  --            CANCEL `ρ₂(a*, c*) ≠ 0`!
  --            `ρ₁(U, V) = [ρ₁(c*, e*) * ρ₁(e*, d*) / ρ₁(c*, d*)] * (ρ₁(a*, V) / ρ₁(a*, U))`!!
  --            WAIT A SECOND!! STOP EVERYTHING!! READ THAT AGAIN!!
  --            Set `f(U) := 1 / ρ₁(a*, U)` = `D₁(a*, U) / N₁(a*, U)` (ONLY 1 fixed generic triple `a*`!),
  --            and pick ANY generic `(a*, c*, d*, e*)` (4 COMPLETELY INDEPENDENT points in `(Fin 3 → K)^4`, ZERO diagonals anywhere!!):
  --            1. From `(4B-FE)` at `(T_bot = a*, T_3 = U, T_0 = c*, T_M = V)`:
  --                 `ρ₂(U, V) = ρ₂(a*, c*) * ρ₁(c*, V) / ρ₁(a*, U)`!
  --            2. Plug `ρ₂(U, V)` into `(4B-FE)` at `(T_bot = U, T_3 = V, T_0 = e*, T_M = d*)`:
  --                 `ρ₁(U, V) * (ρ₂(a*, c*) * ρ₁(c*, d*) / ρ₁(a*, V)) = (ρ₂(a*, c*) * ρ₁(c*, e*) / ρ₁(a*, U)) * ρ₁(e*, d*)`!
  --                 Cancel `ρ₂(a*, c*) ≠ 0`:
  --                 `ρ₁(U, V) = k * f(U) / f(V)` where `k := ρ₁(c*, e*) * ρ₁(e*, d*) / ρ₁(c*, d*) ≠ 0`!!
  --            3. Plug `ρ₁(c*, V) = k * f(c*) / f(V)` BACK into Step 1:
  --                 `ρ₂(U, V) = ρ₂(a*, c*) * (k * f(c*) / f(V)) * f(U) = k' * f(U) / f(V)`
  --                 where `k' := ρ₂(a*, c*) * k * f(c*) ≠ 0`!!
  -- WHOA!! ZERO DIAGONALS!! 100% ELEMENTARY!! WORKS OVER EVERY INFINITE FIELD!!
  -- Pick ONE generic 4-tuple `(b0, s3, s0, m0)` where `Bstar * A11 * At10 * At01 ≠ 0` at `mkV12 b0 s3 s0 m0`:
  have hprod_ne : Bstar * A11 * At10 * At01 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hBstar_ne hA11_ne) hAt10_ne) hAt01_ne
  obtain ⟨g0, hg0⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  let b0 : Fin 3 → K := g0 ∘ tupleBot
  let s3 : Fin 3 → K := g0 ∘ tuple3
  let s0 : Fin 3 → K := g0 ∘ tuple0
  let m0 : Fin 3 → K := g0 ∘ tupleM
  have hg0_mk : eval (mkV12 b0 s3 s0 m0) (Bstar * A11 * At10 * At01) ≠ 0 := by
    have heq : eval (mkV12 b0 s3 s0 m0) (Bstar * A11 * At10 * At01) = eval g0 (Bstar * A11 * At10 * At01) := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hnot : u ≠ w12Sub ∧ u ≠ w3Sub 0 ∧ u ≠ w3Sub 3 := by
        have hmem : u ∈ Bstar.vars ∨ u ∈ A11.vars ∨ u ∈ At10.vars ∨ u ∈ At01.vars := by
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu) with h1 | h4
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h12 | h3
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h12) with ha | hb
              · exact Or.inl ha
              · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr h4))
        rcases hmem with h | h | h | h
        · exact ⟨fun e ↦ hBstar_not.1 (e ▸ h), fun e ↦ hBstar_not.2.1 (e ▸ h), fun e ↦ hBstar_not.2.2 (e ▸ h)⟩
        · exact ⟨fun e ↦ hA11_w12 (e ▸ h), fun e ↦ hA11_y0 (e ▸ h), fun e ↦ hA11_y3 (e ▸ h)⟩
        · exact ⟨fun e ↦ hAt10_not.1 (e ▸ h), fun e ↦ hAt10_not.2.1 (e ▸ h), fun e ↦ hAt10_not.2.2 (e ▸ h)⟩
        · exact ⟨fun e ↦ hAt01_not.1 (e ▸ h), fun e ↦ hAt01_not.2.1 (e ▸ h), fun e ↦ hAt01_not.2.2 (e ▸ h)⟩
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u hnot.1 hnot.2.1 hnot.2.2
      fin_cases k
      · exact mkV12_tupleBot b0 s3 s0 m0 i
      · exact mkV12_tuple3 b0 s3 s0 m0 i
      · exact mkV12_tuple0 b0 s3 s0 m0 i
      · exact mkV12_tupleM b0 s3 s0 m0 i
    rwa [heq]
  simp only [map_mul] at hg0_mk
  have hAt01_g0 := right_ne_zero_of_mul hg0_mk; have h3' := left_ne_zero_of_mul hg0_mk
  have hAt10_g0 := right_ne_zero_of_mul h3'; have h2' := left_ne_zero_of_mul h3'
  have hA11_g0 := right_ne_zero_of_mul h2'
  have hBstar_g0 := left_ne_zero_of_mul h2'
  -- Define 6-variable ratios `N1(U, V) := At01(U, V, s0, m0)`, `D1(U, V) := A11(U, V, s0, m0)`,
  -- `N2(U, V) := At10(U, s3, V, m0)`, `D2(U, V) := A11(U, s3, V, m0)` (as functions `(Fin 3 → K) → (Fin 3 → K) → K`,
  -- backed by polynomials on `Fin 3 ⊕ Fin 3`!).
  let N1 (U V : Fin 3 → K) : K := eval (mkV12 U V s0 m0) At01
  let D1 (U V : Fin 3 → K) : K := eval (mkV12 U V s0 m0) A11
  let N2 (U V : Fin 3 → K) : K := eval (mkV12 U s3 V m0) At10
  let D2 (U V : Fin 3 → K) : K := eval (mkV12 U s3 V m0) A11
  -- Show the 4 exact cross-identities for ALL `(xBot, x3, x0, xM)`:
  have hrat1_L (xBot x3 x0 xM : Fin 3 → K) :
      eval (mkV12 xBot x3 x0 xM) At01 * D1 xBot x3 = eval (mkV12 xBot x3 x0 xM) A11 * N1 xBot x3 := by
    -- By `hcross_d`: both sides times `eval (mkV12 wBot w3 xBot x3) At10` equal `... * eval (mkV12 wBot w3 xBot x3) Bstar`!
    -- Pick `(wBot, w3)` via a polynomial identity in `(xBot, x3, x0, xM)`!
    -- Even better: show `F1 := At01 * rename_{bot,3} D1 - A11 * rename_{bot,3} N1 = 0` directly on `eval ... (rename_{0,M→...} At10) ≠ 0`!
    -- For fixed `(xBot, x3)`, if `∃ wBot w3, eval (mkV12 wBot w3 xBot x3) At10 ≠ 0`, cancel it from `hcross_d`!
    -- Since `eval (mkV12 wBot w3 xBot x3) At10` is a nonzero polynomial in `(wBot, w3, xBot, x3)`, the difference polynomial vanishes!
    have hpoly : ∀ (xB x3' x0' xM' wB w3' : Fin 3 → K),
        eval (mkV12 wB w3' xB x3') At10 *
          (eval (mkV12 xB x3' x0' xM') At01 * D1 xB x3' - eval (mkV12 xB x3' x0' xM') A11 * N1 xB x3') = 0 := by
      intro xB x3' x0' xM' wB w3'
      have h1 := hcross_d xB x3' x0' xM' x0' xM' wB w3'
      have h2 := hcross_d xB x3' s0 m0 s0 m0 wB w3'
      dsimp only [N1, D1]
      linear_combination D1 xB x3' * h1 - eval (mkV12 xB x3' x0' xM') A11 * h2
    -- Note `At10` is nonzero at `(b0, s3, s0, m0)`, so there exist `(wB, w3')` with `At10(wB, w3', ·, ·)` nonzero as a polynomial in `(xB, x3')`!
    let P_at10 (xB x3' : Fin 3 → K) : MvPolynomial NonTop4 K :=
      aeval (fun u : NonTop4 ↦
        if u = tuple0 0 then C (xB 0) else if u = tuple0 1 then C (xB 1) else if u = tuple0 2 then C (xB 2)
        else if u = tupleM 0 then C (x3' 0) else if u = tupleM 1 then C (x3' 1) else if u = tupleM 2 then C (x3' 2)
        else X u) At10
    -- Even simpler: build the 12-variable polynomial in `NonTop4` for `At01 * D1_poly - A11 * N1_poly`, and cancel `At10(b0, s3, ·, ·)`?
    -- Wait: `At10(b0, s3, s0, m0) ≠ 0`, so `eval (mkV12 b0 s3 xB x3') At10` is ALREADY a NONZERO polynomial in `(xB, x3')` (nonzero at `(s0, m0)`!)!!
    let f_at10 : MvPolynomial NonTop4 K :=
      aeval (fun u : NonTop4 ↦
        if u = tupleBot 0 then C (b0 0) else if u = tupleBot 1 then C (b0 1) else if u = tupleBot 2 then C (b0 2)
        else if u = tuple3 0 then C (s3 0) else if u = tuple3 1 then C (s3 1) else if u = tuple3 2 then C (s3 2)
        else if u = tuple0 0 then X (tupleBot 0) else if u = tuple0 1 then X (tupleBot 1) else if u = tuple0 2 then X (tupleBot 2)
        else if u = tupleM 0 then X (tuple3 0) else if u = tupleM 1 then X (tuple3 1) else if u = tupleM 2 then X (tuple3 2)
        else 0) At10
    let f_N1 : MvPolynomial NonTop4 K :=
      aeval (fun u : NonTop4 ↦
        if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
        else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
        else X u) At01
    let f_D1 : MvPolynomial NonTop4 K :=
      aeval (fun u : NonTop4 ↦
        if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
        else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
        else X u) A11
    have hev_ND (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars)
        (xB x3' x0' xM' : Fin 3 → K) :
        eval (mkV12 xB x3' x0' xM') (aeval (fun u : NonTop4 ↦
          if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
          else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
          else X u) R) = eval (mkV12 xB x3' s0 m0) R := by
      rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
      fin_cases k <;> fin_cases i <;>
        simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
    have hev_at10 (xB x3' x0' xM' : Fin 3 → K) :
        eval (mkV12 xB x3' x0' xM') f_at10 = eval (mkV12 b0 s3 xB x3') At10 := by
      dsimp only [f_at10]; rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ hAt10_not.1 (h ▸ hu)) (fun h ↦ hAt10_not.2.1 (h ▸ hu)) (fun h ↦ hAt10_not.2.2 (h ▸ hu))
      fin_cases k <;> fin_cases i <;>
        simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
    have hf_at10_ne : f_at10 ≠ 0 := fun h0 ↦ hAt10_g0 (by
      have := congrArg (MvPolynomial.eval (mkV12 s0 m0 s0 m0)) h0
      rwa [map_zero, hev_at10] at this)
    have hnot_vars (P : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ P.vars) (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) :
        w12Sub ∉ (aeval (fun u : NonTop4 ↦
          if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
          else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
          else X u) P).vars ∧
        w3Sub 0 ∉ (aeval (fun u : NonTop4 ↦
          if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
          else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
          else X u) P).vars ∧
        w3Sub 3 ∉ (aeval (fun u : NonTop4 ↦
          if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
          else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
          else X u) P).vars := by
      have hgen (w : NonTop4) (hw : w ∉ P.vars) :
          w ∉ (aeval (fun u : NonTop4 ↦
            if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
            else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
            else X u) P).vars :=
        notMem_vars_aeval_of_notMem (fun u huw ↦ by
          by_cases h1 : u = tuple0 0; rw [if_pos h1]; simp
          rw [if_neg h1]; by_cases h2 : u = tuple0 1; rw [if_pos h2]; simp
          rw [if_neg h2]; by_cases h3 : u = tuple0 2; rw [if_pos h3]; simp
          rw [if_neg h3]; by_cases h4 : u = tupleM 0; rw [if_pos h4]; simp
          rw [if_neg h4]; by_cases h5 : u = tupleM 1; rw [if_pos h5]; simp
          rw [if_neg h5]; by_cases h6 : u = tupleM 2; rw [if_pos h6]; simp
          rw [if_neg h6]; simp [MvPolynomial.vars_X, huw.symm]) hw
      exact ⟨hgen _ h12, hgen _ h0, hgen _ h3⟩
    have hnot_at10 : w12Sub ∉ f_at10.vars ∧ w3Sub 0 ∉ f_at10.vars ∧ w3Sub 3 ∉ f_at10.vars := by
      have hgen (w : NonTop4) (hw : ∀ (b : Fin 4) (i : Fin 3), v12Tuple b i ≠ w) : w ∉ f_at10.vars := by
        dsimp only [f_at10]
        refine notMem_vars_aeval_of_forall (fun u ↦ ?_) At10
        by_cases h1 : u = tupleBot 0; rw [if_pos h1]; simp
        rw [if_neg h1]; by_cases h2 : u = tupleBot 1; rw [if_pos h2]; simp
        rw [if_neg h2]; by_cases h3 : u = tupleBot 2; rw [if_pos h3]; simp
        rw [if_neg h3]; by_cases h4 : u = tuple3 0; rw [if_pos h4]; simp
        rw [if_neg h4]; by_cases h5 : u = tuple3 1; rw [if_pos h5]; simp
        rw [if_neg h5]; by_cases h6 : u = tuple3 2; rw [if_pos h6]; simp
        rw [if_neg h6]; by_cases h7 : u = tuple0 0; · rw [if_pos h7]; simp [MvPolynomial.vars_X, tupleBot_eq_v12, (hw 0 0).symm]
        rw [if_neg h7]; by_cases h8 : u = tuple0 1; · rw [if_pos h8]; simp [MvPolynomial.vars_X, tupleBot_eq_v12, (hw 0 1).symm]
        rw [if_neg h8]; by_cases h9 : u = tuple0 2; · rw [if_pos h9]; simp [MvPolynomial.vars_X, tupleBot_eq_v12, (hw 0 2).symm]
        rw [if_neg h9]; by_cases h10 : u = tupleM 0; · rw [if_pos h10]; simp [MvPolynomial.vars_X, tuple3_eq_v12, (hw 1 0).symm]
        rw [if_neg h10]; by_cases h11 : u = tupleM 1; · rw [if_pos h11]; simp [MvPolynomial.vars_X, tuple3_eq_v12, (hw 1 1).symm]
        rw [if_neg h11]; by_cases h12 : u = tupleM 2; · rw [if_pos h12]; simp [MvPolynomial.vars_X, tuple3_eq_v12, (hw 1 2).symm]
        rw [if_neg h12]; simp
      exact ⟨hgen _ (fun b i ↦ (v12Tuple_ne_excluded b i).1),
        hgen _ (fun b i ↦ (v12Tuple_ne_excluded b i).2.1),
        hgen _ (fun b i ↦ (v12Tuple_ne_excluded b i).2.2)⟩
    have hmul_zero : f_at10 * (At01 * f_D1 - A11 * f_N1) = 0 := by
      refine eq_zero_of_eval_mkV12_zero ?_ ?_ ?_ fun xB x3' x0' xM' ↦ ?_
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnot_at10.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hAt01_not.1 (hnot_vars A11 hA11_w12 hA11_y0 hA11_y3).1
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hA11_w12 (hnot_vars At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2).1
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnot_at10.2.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hAt01_not.2.1 (hnot_vars A11 hA11_w12 hA11_y0 hA11_y3).2.1
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hA11_y0 (hnot_vars At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2).2.1
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnot_at10.2.2 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hAt01_not.2.2 (hnot_vars A11 hA11_w12 hA11_y0 hA11_y3).2.2
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hA11_y3 (hnot_vars At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2).2.2
      · rw [map_mul, map_sub, map_mul, map_mul, hev_at10,
          hev_ND A11 hA11_w12 hA11_y0 hA11_y3, hev_ND At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2]
        exact hpoly xB x3' x0' xM' b0 s3
    have hdiff0 : At01 * f_D1 - A11 * f_N1 = 0 := (mul_eq_zero.mp hmul_zero).resolve_left hf_at10_ne
    have hev := congrArg (MvPolynomial.eval (mkV12 xBot x3 x0 xM)) hdiff0
    rw [map_zero, map_sub, map_mul, map_mul,
      hev_ND A11 hA11_w12 hA11_y0 hA11_y3, hev_ND At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2] at hev
    exact sub_eq_zero.mp hev
  -- Now immediately get `hrat1_R` (`B* * D1(x0, xM) = At10 * N1(x0, xM)`)!
  have hrat1_R (xBot x3 x0 xM : Fin 3 → K) :
      eval (mkV12 xBot x3 x0 xM) Bstar * D1 x0 xM = eval (mkV12 xBot x3 x0 xM) At10 * N1 x0 xM := by
    have h1 := hcross_d x0 xM s0 m0 s0 m0 xBot x3
    dsimp only [N1, D1]; linear_combination -h1
  -- Symmetrically, from `hcross_rev`, get `hrat2_R` and `hrat2_L`!
  have hrat2_R (xBot x3 x0 xM : Fin 3 → K) :
      eval (mkV12 xBot x3 x0 xM) Bstar * D2 x3 xM = eval (mkV12 xBot x3 x0 xM) At01 * N2 x3 xM := by
    have h1 := hcross_rev x3 s3 xM m0 s3 m0 xBot x0
    dsimp only [N2, D2]; linear_combination -h1
  have hrat2_L (xBot x3 x0 xM : Fin 3 → K) :
      eval (mkV12 xBot x3 x0 xM) At10 * D2 xBot x0 = eval (mkV12 xBot x3 x0 xM) A11 * N2 xBot x0 := by
    let f_at01 : MvPolynomial NonTop4 K :=
      aeval (fun u : NonTop4 ↦
        if u = tupleBot 0 then C (b0 0) else if u = tupleBot 1 then C (b0 1) else if u = tupleBot 2 then C (b0 2)
        else if u = tuple0 0 then C (s0 0) else if u = tuple0 1 then C (s0 1) else if u = tuple0 2 then C (s0 2)
        else if u = tuple3 0 then X (tupleBot 0) else if u = tuple3 1 then X (tupleBot 1) else if u = tuple3 2 then X (tupleBot 2)
        else if u = tupleM 0 then X (tuple0 0) else if u = tupleM 1 then X (tuple0 1) else if u = tupleM 2 then X (tuple0 2)
        else 0) At01
    let spec2 (R : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K :=
      aeval (fun u : NonTop4 ↦
        if u = tuple3 0 then C (s3 0) else if u = tuple3 1 then C (s3 1) else if u = tuple3 2 then C (s3 2)
        else if u = tupleM 0 then C (m0 0) else if u = tupleM 1 then C (m0 1) else if u = tupleM 2 then C (m0 2)
        else X u) R
    have hev_spec2 (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars)
        (xB x3' x0' xM' : Fin 3 → K) :
        eval (mkV12 xB x3' x0' xM') (spec2 R) = eval (mkV12 xB s3 x0' m0) R := by
      dsimp only [spec2]; rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
      fin_cases k <;> fin_cases i <;>
        simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
    have hev_at01 (xB x3' x0' xM' : Fin 3 → K) :
        eval (mkV12 xB x3' x0' xM') f_at01 = eval (mkV12 b0 xB s0 x0') At01 := by
      dsimp only [f_at01]; rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ hAt01_not.1 (h ▸ hu)) (fun h ↦ hAt01_not.2.1 (h ▸ hu)) (fun h ↦ hAt01_not.2.2 (h ▸ hu))
      fin_cases k <;> fin_cases i <;>
        simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
    have hf_at01_ne : f_at01 ≠ 0 := fun h0 ↦ hAt01_g0 (by
      have := congrArg (MvPolynomial.eval (mkV12 s3 s3 m0 m0)) h0
      rwa [map_zero, hev_at01] at this)
    have hnot_spec2 (P : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ P.vars) (h0 : w3Sub 0 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) :
        w12Sub ∉ (spec2 P).vars ∧ w3Sub 0 ∉ (spec2 P).vars ∧ w3Sub 3 ∉ (spec2 P).vars := by
      have hgen (w : NonTop4) (hw : w ∉ P.vars) : w ∉ (spec2 P).vars := by
        dsimp only [spec2]
        exact notMem_vars_aeval_of_notMem (fun u huw ↦ by
          by_cases h1 : u = tuple3 0; rw [if_pos h1]; simp
          rw [if_neg h1]; by_cases h2 : u = tuple3 1; rw [if_pos h2]; simp
          rw [if_neg h2]; by_cases h3 : u = tuple3 2; rw [if_pos h3]; simp
          rw [if_neg h3]; by_cases h4 : u = tupleM 0; rw [if_pos h4]; simp
          rw [if_neg h4]; by_cases h5 : u = tupleM 1; rw [if_pos h5]; simp
          rw [if_neg h5]; by_cases h6 : u = tupleM 2; rw [if_pos h6]; simp
          rw [if_neg h6]; simp [MvPolynomial.vars_X, huw.symm]) hw
      exact ⟨hgen _ h12, hgen _ h0, hgen _ h3⟩
    have hnot_at01 : w12Sub ∉ f_at01.vars ∧ w3Sub 0 ∉ f_at01.vars ∧ w3Sub 3 ∉ f_at01.vars := by
      have hgen (w : NonTop4) (hw : ∀ (b : Fin 4) (i : Fin 3), v12Tuple b i ≠ w) : w ∉ f_at01.vars := by
        dsimp only [f_at01]
        refine notMem_vars_aeval_of_forall (fun u ↦ ?_) At01
        by_cases h1 : u = tupleBot 0; rw [if_pos h1]; simp
        rw [if_neg h1]; by_cases h2 : u = tupleBot 1; rw [if_pos h2]; simp
        rw [if_neg h2]; by_cases h3 : u = tupleBot 2; rw [if_pos h3]; simp
        rw [if_neg h3]; by_cases h4 : u = tuple0 0; rw [if_pos h4]; simp
        rw [if_neg h4]; by_cases h5 : u = tuple0 1; rw [if_pos h5]; simp
        rw [if_neg h5]; by_cases h6 : u = tuple0 2; rw [if_pos h6]; simp
        rw [if_neg h6]; by_cases h7 : u = tuple3 0; · rw [if_pos h7]; simp [MvPolynomial.vars_X, tupleBot_eq_v12, (hw 0 0).symm]
        rw [if_neg h7]; by_cases h8 : u = tuple3 1; · rw [if_pos h8]; simp [MvPolynomial.vars_X, tupleBot_eq_v12, (hw 0 1).symm]
        rw [if_neg h8]; by_cases h9 : u = tuple3 2; · rw [if_pos h9]; simp [MvPolynomial.vars_X, tupleBot_eq_v12, (hw 0 2).symm]
        rw [if_neg h9]; by_cases h10 : u = tupleM 0; · rw [if_pos h10]; simp [MvPolynomial.vars_X, tuple0_eq_v12, (hw 2 0).symm]
        rw [if_neg h10]; by_cases h11 : u = tupleM 1; · rw [if_pos h11]; simp [MvPolynomial.vars_X, tuple0_eq_v12, (hw 2 1).symm]
        rw [if_neg h11]; by_cases h12 : u = tupleM 2; · rw [if_pos h12]; simp [MvPolynomial.vars_X, tuple0_eq_v12, (hw 2 2).symm]
        rw [if_neg h12]; simp
      exact ⟨hgen _ (fun b i ↦ (v12Tuple_ne_excluded b i).1),
        hgen _ (fun b i ↦ (v12Tuple_ne_excluded b i).2.1),
        hgen _ (fun b i ↦ (v12Tuple_ne_excluded b i).2.2)⟩
    have hmul_zero : f_at01 * (At10 * spec2 A11 - A11 * spec2 At10) = 0 := by
      refine eq_zero_of_eval_mkV12_zero ?_ ?_ ?_ fun xB x3' x0' xM' ↦ ?_
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnot_at01.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hAt10_not.1 (hnot_spec2 A11 hA11_w12 hA11_y0 hA11_y3).1
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hA11_w12 (hnot_spec2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2).1
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnot_at01.2.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hAt10_not.2.1 (hnot_spec2 A11 hA11_w12 hA11_y0 hA11_y3).2.1
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hA11_y0 (hnot_spec2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2).2.1
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hnot_at01.2.2 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hAt10_not.2.2 (hnot_spec2 A11 hA11_w12 hA11_y0 hA11_y3).2.2
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hA11_y3 (hnot_spec2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2).2.2
      · rw [map_mul, map_sub, map_mul, map_mul, hev_at01,
          hev_spec2 A11 hA11_w12 hA11_y0 hA11_y3, hev_spec2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2]
        have h1 := hcross_rev xB x3' x0' xM' x3' xM' b0 s0
        have h2 := hcross_rev xB s3 x0' m0 s3 m0 b0 s0
        linear_combination eval (mkV12 xB s3 x0' m0) A11 * h1 - eval (mkV12 xB x3' x0' xM') A11 * h2
    have hdiff0 : At10 * spec2 A11 - A11 * spec2 At10 = 0 := (mul_eq_zero.mp hmul_zero).resolve_left hf_at01_ne
    have hev := congrArg (MvPolynomial.eval (mkV12 xBot x3 x0 xM)) hdiff0
    rw [map_zero, map_sub, map_mul, map_mul,
      hev_spec2 A11 hA11_w12 hA11_y0 hA11_y3, hev_spec2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2] at hev
    exact sub_eq_zero.mp hev
  -- **Functional Equation `(4B-FE)`** as a polynomial identity in ALL `(xBot, x3, x0, xM) ∈ (Fin 3 → K)^4`!
  -- First package `N1, D1, N2, D2` as polynomials on `Fin 3 ⊕ Fin 3` so we can embed them into `Fin 4 × Fin 3`!
  let poly1 (R : MvPolynomial NonTop4 K) : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
    aeval (fun u : NonTop4 ↦
      if u = tupleBot 0 then X (Sum.inl 0) else if u = tupleBot 1 then X (Sum.inl 1) else if u = tupleBot 2 then X (Sum.inl 2)
      else if u = tuple3 0 then X (Sum.inr 0) else if u = tuple3 1 then X (Sum.inr 1) else if u = tuple3 2 then X (Sum.inr 2)
      else C (mkV12 0 0 s0 m0 u)) R
  let poly2 (R : MvPolynomial NonTop4 K) : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
    aeval (fun u : NonTop4 ↦
      if u = tupleBot 0 then X (Sum.inl 0) else if u = tupleBot 1 then X (Sum.inl 1) else if u = tupleBot 2 then X (Sum.inl 2)
      else if u = tuple0 0 then X (Sum.inr 0) else if u = tuple0 1 then X (Sum.inr 1) else if u = tuple0 2 then X (Sum.inr 2)
      else C (mkV12 0 s3 0 m0 u)) R
  have hev_poly1 (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars)
      (U V : Fin 3 → K) : eval (Sum.elim U V) (poly1 R) = eval (mkV12 U V s0 m0) R := by
    dsimp only [poly1]; rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
    fin_cases k <;> fin_cases i <;>
      simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
  have hev_poly2 (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars)
      (U V : Fin 3 → K) : eval (Sum.elim U V) (poly2 R) = eval (mkV12 U s3 V m0) R := by
    dsimp only [poly2]; rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u (fun h ↦ h12 (h ▸ hu)) (fun h ↦ h0 (h ▸ hu)) (fun h ↦ h3 (h ▸ hu))
    fin_cases k <;> fin_cases i <;>
      simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
  -- Embed `(Fin 3 ⊕ Fin 3)` into `Fin 4 × Fin 3` via slots `i, j : Fin 4`:
  let emb (i j : Fin 4) : Fin 3 ⊕ Fin 3 → Fin 4 × Fin 3 := Sum.elim (fun r ↦ (i, r)) (fun r ↦ (j, r))
  have hemb_inj {i j : Fin 4} (hij : i ≠ j) : Function.Injective (emb i j) := by
    rintro (a | a) (b | b) h <;> simp only [emb, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h
    · exact congrArg Sum.inl h.2
    · exact absurd h.1 hij
    · exact absurd h.1.symm hij
    · exact congrArg Sum.inr h.2
  let P_N1 := poly1 At01; let P_D1 := poly1 A11
  let P_N2 := poly2 At10; let P_D2 := poly2 A11
  have hPN1_ne : P_N1 ≠ 0 := fun h0 ↦ hAt01_g0 (by
    have := congrArg (MvPolynomial.eval (Sum.elim b0 s3)) h0
    rwa [map_zero, hev_poly1 At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2] at this)
  have hPD1_ne : P_D1 ≠ 0 := fun h0 ↦ hA11_g0 (by
    have := congrArg (MvPolynomial.eval (Sum.elim b0 s3)) h0
    rwa [map_zero, hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3] at this)
  have hPN2_ne : P_N2 ≠ 0 := fun h0 ↦ hAt10_g0 (by
    have := congrArg (MvPolynomial.eval (Sum.elim b0 s0)) h0
    rwa [map_zero, hev_poly2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2] at this)
  have hPD2_ne : P_D2 ≠ 0 := fun h0 ↦ hA11_g0 (by
    have := congrArg (MvPolynomial.eval (Sum.elim b0 s0)) h0
    rwa [map_zero, hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3] at this)
  -- Prove `(4B-FE)` for ALL `(xBot, x3, x0, xM)`:
  have hFE (xBot x3 x0 xM : Fin 3 → K) :
      N1 xBot x3 * N2 x3 xM * D2 xBot x0 * D1 x0 xM =
        D1 xBot x3 * D2 x3 xM * N2 xBot x0 * N1 x0 xM := by
    let G_AB : MvPolynomial (Fin 4 × Fin 3) K :=
      aeval (fun u : NonTop4 ↦
        if u = tupleBot 0 then X (0, 0) else if u = tupleBot 1 then X (0, 1) else if u = tupleBot 2 then X (0, 2)
        else if u = tuple3 0 then X (1, 0) else if u = tuple3 1 then X (1, 1) else if u = tuple3 2 then X (1, 2)
        else if u = tuple0 0 then X (2, 0) else if u = tuple0 1 then X (2, 1) else if u = tuple0 2 then X (2, 2)
        else if u = tupleM 0 then X (3, 0) else if u = tupleM 1 then X (3, 1) else if u = tupleM 2 then X (3, 2)
        else 0) (A11 * Bstar)
    have hev_GAB (f : Fin 4 × Fin 3 → K) :
        eval f G_AB = eval (mkV12 (fun r ↦ f (0, r)) (fun r ↦ f (1, r)) (fun r ↦ f (2, r)) (fun r ↦ f (3, r))) (A11 * Bstar) := by
      dsimp only [G_AB]; rw [eval_aeval_eq]; refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hnot : u ≠ w12Sub ∧ u ≠ w3Sub 0 ∧ u ≠ w3Sub 3 := by
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hu) with h | h
        · exact ⟨fun e ↦ hA11_w12 (e ▸ h), fun e ↦ hA11_y0 (e ▸ h), fun e ↦ hA11_y3 (e ▸ h)⟩
        · exact ⟨fun e ↦ hBstar_not.1 (e ▸ h), fun e ↦ hBstar_not.2.1 (e ▸ h), fun e ↦ hBstar_not.2.2 (e ▸ h)⟩
      obtain ⟨⟨k, i⟩, rfl⟩ := v12_mem_range_v12Tuple u hnot.1 hnot.2.1 hnot.2.2
      fin_cases k <;> fin_cases i <;>
        simp [tupleBot_eq_v12, tuple3_eq_v12, tuple0_eq_v12, tupleM_eq_v12, v12Tuple_eq_iff, Fin.ext_iff, mkV12_v12Tuple]
    have hGAB_ne : G_AB ≠ 0 := fun h0 ↦ mul_ne_zero hA11_g0 hBstar_g0 (by
      let f0 : Fin 4 × Fin 3 → K := fun p ↦ match p.1 with | 0 => b0 p.2 | 1 => s3 p.2 | 2 => s0 p.2 | 3 => m0 p.2
      have := congrArg (MvPolynomial.eval f0) h0
      rw [map_zero, hev_GAB, map_mul] at this; exact this)
    let FE_poly : MvPolynomial (Fin 4 × Fin 3) K :=
      rename (emb 0 1) P_N1 * rename (emb 1 3) P_N2 * rename (emb 0 2) P_D2 * rename (emb 2 3) P_D1 -
      rename (emb 0 1) P_D1 * rename (emb 1 3) P_D2 * rename (emb 0 2) P_N2 * rename (emb 2 3) P_N1
    have hev_FE (f : Fin 4 × Fin 3 → K) :
        eval f FE_poly =
          N1 (fun r ↦ f (0, r)) (fun r ↦ f (1, r)) * N2 (fun r ↦ f (1, r)) (fun r ↦ f (3, r)) *
            D2 (fun r ↦ f (0, r)) (fun r ↦ f (2, r)) * D1 (fun r ↦ f (2, r)) (fun r ↦ f (3, r)) -
          D1 (fun r ↦ f (0, r)) (fun r ↦ f (1, r)) * D2 (fun r ↦ f (1, r)) (fun r ↦ f (3, r)) *
            N2 (fun r ↦ f (0, r)) (fun r ↦ f (2, r)) * N1 (fun r ↦ f (2, r)) (fun r ↦ f (3, r)) := by
      dsimp only [FE_poly, P_N1, P_D1, P_N2, P_D2, N1, D1, N2, D2]
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        eval_rename, eval_rename, eval_rename, eval_rename, eval_rename, eval_rename, eval_rename, eval_rename]
      have hc (i j : Fin 4) : f ∘ emb i j = Sum.elim (fun r ↦ f (i, r)) (fun r ↦ f (j, r)) := by
        funext s; rcases s with r | r <;> rfl
      simp only [hc, hev_poly1 At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
        hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3,
        hev_poly2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2,
        hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3]
    have hFE0 : FE_poly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGAB_ne fun f hf ↦ ?_
      rw [hev_GAB, map_mul] at hf
      rw [hev_FE]
      set u0 : Fin 3 → K := fun r ↦ f (0, r)
      set u1 : Fin 3 → K := fun r ↦ f (1, r)
      set u2 : Fin 3 → K := fun r ↦ f (2, r)
      set u3 : Fin 3 → K := fun r ↦ f (3, r)
      have h1L := hrat1_L u0 u1 u2 u3
      have h2R := hrat2_R u0 u1 u2 u3
      have h2L := hrat2_L u0 u1 u2 u3
      have h1R := hrat1_R u0 u1 u2 u3
      have hAB1 : eval (mkV12 u0 u1 u2 u3) Bstar * D2 u1 u3 * D1 u0 u1 =
          eval (mkV12 u0 u1 u2 u3) A11 * N1 u0 u1 * N2 u1 u3 := by
        linear_combination D1 u0 u1 * h2R + N2 u1 u3 * h1L
      have hAB2 : eval (mkV12 u0 u1 u2 u3) Bstar * D1 u2 u3 * D2 u0 u2 =
          eval (mkV12 u0 u1 u2 u3) A11 * N2 u0 u2 * N1 u2 u3 := by
        linear_combination D2 u0 u2 * h1R + N1 u2 u3 * h2L
      refine mul_left_cancel₀ hf ?_
      rw [mul_zero]
      linear_combination eval (mkV12 u0 u1 u2 u3) Bstar * D1 u2 u3 * D2 u0 u2 * (-hAB1) +
        eval (mkV12 u0 u1 u2 u3) Bstar * D2 u1 u3 * D1 u0 u1 * hAB2
    let f1 : Fin 4 × Fin 3 → K := fun p ↦ match p.1 with | 0 => xBot p.2 | 1 => x3 p.2 | 2 => x0 p.2 | 3 => xM p.2
    have h0 := congrArg (MvPolynomial.eval f1) hFE0
    rw [map_zero, hev_FE] at h0
    exact sub_eq_zero.mp h0
  -- **Separate `(4B-FE)` with 4 independent generic triples `(a*, c*, d*, e*)` (ZERO diagonals!)**
  let G_sep : MvPolynomial (Fin 4 × Fin 3) K :=
    rename (emb 0 1) P_N1 * rename (emb 0 1) P_D1 *
    rename (emb 0 1) P_N2 * rename (emb 0 1) P_D2 *
    rename (emb 1 3) P_N1 * rename (emb 1 3) P_D1 *
    rename (emb 3 2) P_N1 * rename (emb 3 2) P_D1 *
    rename (emb 1 2) P_N1 * rename (emb 1 2) P_D1 *
    rename (emb 0 2) P_D2 * rename (emb 0 3) P_D2
  have hGsep_ne : G_sep ≠ 0 := by
    have hr (i j : Fin 4) (hij : i ≠ j) (P : MvPolynomial (Fin 3 ⊕ Fin 3) K) (hP : P ≠ 0) :
        rename (emb i j) P ≠ 0 := fun h0 ↦ hP (rename_injective _ (hemb_inj hij) (h0.trans (map_zero _).symm))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hr 0 1 (by decide) P_N1 hPN1_ne) (hr 0 1 (by decide) P_D1 hPD1_ne))
        (hr 0 1 (by decide) P_N2 hPN2_ne)) (hr 0 1 (by decide) P_D2 hPD2_ne))
        (hr 1 3 (by decide) P_N1 hPN1_ne)) (hr 1 3 (by decide) P_D1 hPD1_ne))
        (hr 3 2 (by decide) P_N1 hPN1_ne)) (hr 3 2 (by decide) P_D1 hPD1_ne))
        (hr 1 2 (by decide) P_N1 hPN1_ne)) (hr 1 2 (by decide) P_D1 hPD1_ne))
        (hr 0 2 (by decide) P_D2 hPD2_ne)) (hr 0 3 (by decide) P_D2 hPD2_ne)
  obtain ⟨fstar, hfstar⟩ := CubeType.exists_eval_ne_zero_iff.mpr hGsep_ne
  let aS : Fin 3 → K := fun r ↦ fstar (0, r)
  let cS : Fin 3 → K := fun r ↦ fstar (1, r)
  let dS : Fin 3 → K := fun r ↦ fstar (2, r)
  let eS : Fin 3 → K := fun r ↦ fstar (3, r)
  have hstar_ne : N1 aS cS ≠ 0 ∧ D1 aS cS ≠ 0 ∧ N2 aS cS ≠ 0 ∧ D2 aS cS ≠ 0 ∧
      N1 cS eS ≠ 0 ∧ D1 cS eS ≠ 0 ∧ N1 eS dS ≠ 0 ∧ D1 eS dS ≠ 0 ∧
      N1 cS dS ≠ 0 ∧ D1 cS dS ≠ 0 ∧ D2 aS dS ≠ 0 ∧ D2 aS eS ≠ 0 := by
    dsimp only [G_sep] at hfstar
    simp only [map_mul, eval_rename] at hfstar
    have hc (i j : Fin 4) : fstar ∘ emb i j = Sum.elim (fun r ↦ fstar (i, r)) (fun r ↦ fstar (j, r)) := by
      funext s; rcases s with r | r <;> rfl
    simp only [hc, P_N1, P_D1, P_N2, P_D2,
      hev_poly1 At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
      hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3,
      hev_poly2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2,
      hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3] at hfstar
    have h11 := right_ne_zero_of_mul hfstar; have r11 := left_ne_zero_of_mul hfstar
    have h10 := right_ne_zero_of_mul r11; have r10 := left_ne_zero_of_mul r11
    have h9 := right_ne_zero_of_mul r10; have r9 := left_ne_zero_of_mul r10
    have h8 := right_ne_zero_of_mul r9; have r8 := left_ne_zero_of_mul r9
    have h7 := right_ne_zero_of_mul r8; have r7 := left_ne_zero_of_mul r8
    have h6 := right_ne_zero_of_mul r7; have r6 := left_ne_zero_of_mul r7
    have h5 := right_ne_zero_of_mul r6; have r5 := left_ne_zero_of_mul r6
    have h4 := right_ne_zero_of_mul r5; have r4 := left_ne_zero_of_mul r5
    have h3 := right_ne_zero_of_mul r4; have r3 := left_ne_zero_of_mul r4
    have h2 := right_ne_zero_of_mul r3; have r2 := left_ne_zero_of_mul r3
    exact ⟨left_ne_zero_of_mul r2, right_ne_zero_of_mul r2, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  -- Define `p0 := specV12_3 aS s0 m0 A11` (`D1(aS, ·)`) and `q0 := specV12_3 aS s0 m0 At01` (`N1(aS, ·)`)!
  let p0 : MvPolynomial (Fin 3) K := specV12_3 aS s0 m0 A11
  let q0 : MvPolynomial (Fin 3) K := specV12_3 aS s0 m0 At01
  have hp0_ne : p0 ≠ 0 := fun h0 ↦ hstar_ne.2.1 (by
    have := congrArg (MvPolynomial.eval cS) h0; rwa [map_zero, eval_specV12_3] at this)
  have hq0_ne : q0 ≠ 0 := fun h0 ↦ hstar_ne.1 (by
    have := congrArg (MvPolynomial.eval cS) h0; rwa [map_zero, eval_specV12_3] at this)
  obtain ⟨p, q, g, hp_ne, hq_ne, hg_ne, hp0_eq, hq0_eq, hrel, hp_deg, hq_deg⟩ :=
    exists_coprime_triple hp0_ne hq0_ne (degreeOf_specV12_3_le aS s0 m0 hA11_deg) (degreeOf_specV12_3_le aS s0 m0 hAt01_deg)
  -- Constants `k` and `k'`:
  let k : K := (N1 cS eS * N1 eS dS * D1 cS dS) / (D1 cS eS * D1 eS dS * N1 cS dS)
  let k' : K := (N2 aS cS * k * D1 aS cS) / (D2 aS cS * N1 aS cS)
  have hk_ne : k ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero hstar_ne.2.2.2.2.1 hstar_ne.2.2.2.2.2.2.1) hstar_ne.2.2.2.2.2.2.2.2.2.1)
    (mul_ne_zero (mul_ne_zero hstar_ne.2.2.2.2.2.1 hstar_ne.2.2.2.2.2.2.2.1) hstar_ne.2.2.2.2.2.2.2.2.1)
  have hk'_ne : k' ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero hstar_ne.2.2.1 hk_ne) hstar_ne.2.1)
    (mul_ne_zero hstar_ne.2.2.2.1 hstar_ne.1)
  -- Helper: `D1(aS, U) = g(U) * p(U)` and `N1(aS, U) = g(U) * q(U)`!
  have hD1_aS (U : Fin 3 → K) : D1 aS U = eval U g * eval U p := by
    have := congrArg (MvPolynomial.eval U) hp0_eq; rwa [eval_specV12_3, map_mul] at this
  have hN1_aS (U : Fin 3 → K) : N1 aS U = eval U g * eval U q := by
    have := congrArg (MvPolynomial.eval U) hq0_eq; rwa [eval_specV12_3, map_mul] at this
  have hgcS_ne : eval cS g ≠ 0 := left_ne_zero_of_mul (hD1_aS cS ▸ hstar_ne.2.1)
  have hpcS_ne : eval cS p ≠ 0 := right_ne_zero_of_mul (hD1_aS cS ▸ hstar_ne.2.1)
  have hqcS_ne : eval cS q ≠ 0 := right_ne_zero_of_mul (hN1_aS cS ▸ hstar_ne.1)
  -- Step 1: `N1(U, V) * q(U) * p(V) = k * D1(U, V) * p(U) * q(V)` for ALL `U, V : Fin 3 → K`!
  have hN1_sep (U V : Fin 3 → K) :
      N1 U V * eval U q * eval V p = k * D1 U V * eval U p * eval V q := by
    let Diff1 : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
      P_N1 * rename Sum.inl q * rename Sum.inr p - C k * P_D1 * rename Sum.inl p * rename Sum.inr q
    let Guard1 : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
      rename Sum.inl g * rename Sum.inr g *
      aeval (Sum.elim (fun r ↦ X (Sum.inl r)) (fun r ↦ C (eS r))) P_D2 *
      aeval (Sum.elim (fun r ↦ X (Sum.inr r)) (fun r ↦ C (dS r))) P_D2
    have hev_D2e (f : Fin 3 ⊕ Fin 3 → K) :
        eval f (aeval (Sum.elim (fun r ↦ X (Sum.inl r)) (fun r ↦ C (eS r))) P_D2) =
          D2 (fun r ↦ f (Sum.inl r)) eS := by
      rw [eval_aeval_eq]
      have h1 : (fun s : Fin 3 ⊕ Fin 3 ↦ eval f (Sum.elim (fun r ↦ X (Sum.inl r)) (fun r ↦ C (eS r)) s)) =
          Sum.elim (fun r ↦ f (Sum.inl r)) eS := by funext s; rcases s with r | r <;> simp
      rw [h1]; exact hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3 _ _
    have hev_D2d (f : Fin 3 ⊕ Fin 3 → K) :
        eval f (aeval (Sum.elim (fun r ↦ X (Sum.inr r)) (fun r ↦ C (dS r))) P_D2) =
          D2 (fun r ↦ f (Sum.inr r)) dS := by
      rw [eval_aeval_eq]
      have h1 : (fun s : Fin 3 ⊕ Fin 3 ↦ eval f (Sum.elim (fun r ↦ X (Sum.inr r)) (fun r ↦ C (dS r)) s)) =
          Sum.elim (fun r ↦ f (Sum.inr r)) dS := by funext s; rcases s with r | r <;> simp
      rw [h1]; exact hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3 _ _
    have hGuard1_ne : Guard1 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero
        (fun h0 ↦ hg_ne (rename_injective _ Sum.inl_injective (h0.trans (map_zero _).symm)))
        (fun h0 ↦ hg_ne (rename_injective _ Sum.inr_injective (h0.trans (map_zero _).symm)))) ?_) ?_
      · intro h0; apply hstar_ne.2.2.2.2.2.2.2.2.2.2.2
        have := congrArg (MvPolynomial.eval (Sum.elim aS aS)) h0
        rwa [map_zero, hev_D2e] at this
      · intro h0; apply hstar_ne.2.2.2.2.2.2.2.2.2.2.1
        have := congrArg (MvPolynomial.eval (Sum.elim aS aS)) h0
        rwa [map_zero, hev_D2d] at this
    have hDiff1_zero : Diff1 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGuard1_ne fun f hf ↦ ?_
      dsimp only [Guard1, Diff1] at hf ⊢
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, hev_D2e, hev_D2d] at hf
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, eval_C,
        eval_rename, eval_rename, eval_rename, eval_rename]
      have hf_eq : f = Sum.elim (fun r ↦ f (Sum.inl r)) (fun r ↦ f (Sum.inr r)) := by
        funext s; rcases s with r | r <;> rfl
      rw [hf_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, hev_poly1 At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
        hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3]
      set U' : Fin 3 → K := fun r ↦ f (Sum.inl r)
      set V' : Fin 3 → K := fun r ↦ f (Sum.inr r)
      have hA := hFE aS V' cS dS
      have hB := hFE aS U' cS eS
      have hC := hFE U' V' eS dS
      have hD1U := hD1_aS U'; have hN1U := hN1_aS U'
      have hD1V := hD1_aS V'; have hN1V := hN1_aS V'
      have hden_ne : D1 cS eS * D1 eS dS * N1 cS dS ≠ 0 :=
        mul_ne_zero (mul_ne_zero hstar_ne.2.2.2.2.2.1 hstar_ne.2.2.2.2.2.2.2.1) hstar_ne.2.2.2.2.2.2.2.2.1
      have hfac_ne : D2 V' dS * D2 U' eS * N2 aS cS * eval U' g * eval V' g * (D1 cS eS * D1 eS dS * N1 cS dS) ≠ 0 := by
        have h3 := right_ne_zero_of_mul hf; have r3 := left_ne_zero_of_mul hf
        have h2 := right_ne_zero_of_mul r3; have r2 := left_ne_zero_of_mul r3
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h2)
          hstar_ne.2.2.1) (left_ne_zero_of_mul r2)) (right_ne_zero_of_mul r2)) hden_ne
      refine mul_left_cancel₀ hfac_ne ?_
      rw [mul_zero]
      have hk_eq : k * (D1 cS eS * D1 eS dS * N1 cS dS) = N1 cS eS * N1 eS dS * D1 cS dS :=
        div_mul_cancel₀ _ hden_ne
      have hcore : D2 V' dS * D2 U' eS * N2 aS cS *
          (N1 U' V' * N1 aS U' * D1 aS V' * (D1 cS eS * D1 eS dS * N1 cS dS) -
           D1 U' V' * D1 aS U' * N1 aS V' * (N1 cS eS * N1 eS dS * D1 cS dS)) = 0 := by
        linear_combination
          N1 aS U' * N1 aS V' * D2 aS cS * D1 cS dS * D1 cS eS * hC
          - N1 U' V' * N1 aS U' * D2 U' eS * D1 eS dS * D1 cS eS * hA
          + D1 U' V' * N1 aS V' * D2 V' dS * N1 eS dS * D1 cS dS * hB
      rw [hN1U, hD1V, hD1U, hN1V] at hcore
      linear_combination hcore - D2 V' dS * D2 U' eS * N2 aS cS * eval U' g * eval V' g *
        D1 U' V' * eval U' p * eval V' q * hk_eq
    have h0 := congrArg (MvPolynomial.eval (Sum.elim U V)) hDiff1_zero
    dsimp only [Diff1] at h0
    rw [map_zero, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, eval_C,
      eval_rename, eval_rename, eval_rename, eval_rename,
      hev_poly1 At01 hAt01_not.1 hAt01_not.2.1 hAt01_not.2.2,
      hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3] at h0
    exact sub_eq_zero.mp h0
  -- Step 2: `N2(U, V) * q(U) * p(V) = k' * D2(U, V) * p(U) * q(V)` for ALL `U, V : Fin 3 → K`!
  have hN2_sep (U V : Fin 3 → K) :
      N2 U V * eval U q * eval V p = k' * D2 U V * eval U p * eval V q := by
    let Diff2 : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
      P_N2 * rename Sum.inl q * rename Sum.inr p - C k' * P_D2 * rename Sum.inl p * rename Sum.inr q
    let Guard2 : MvPolynomial (Fin 3 ⊕ Fin 3) K :=
      rename Sum.inl g * aeval (Sum.elim (fun r ↦ C (cS r)) (fun r ↦ X (Sum.inr r))) P_D1
    have hev_D1c (f : Fin 3 ⊕ Fin 3 → K) :
        eval f (aeval (Sum.elim (fun r ↦ C (cS r)) (fun r ↦ X (Sum.inr r))) P_D1) =
          D1 cS (fun r ↦ f (Sum.inr r)) := by
      rw [eval_aeval_eq]
      have h1 : (fun s : Fin 3 ⊕ Fin 3 ↦ eval f (Sum.elim (fun r ↦ C (cS r)) (fun r ↦ X (Sum.inr r)) s)) =
          Sum.elim cS (fun r ↦ f (Sum.inr r)) := by funext s; rcases s with r | r <;> simp
      rw [h1]; exact hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3 _ _
    have hGuard2_ne : Guard2 ≠ 0 := by
      refine mul_ne_zero
        (fun h0 ↦ hg_ne (rename_injective _ Sum.inl_injective (h0.trans (map_zero _).symm))) ?_
      intro h0; apply hstar_ne.2.2.2.2.2.2.2.2.2.1
      have := congrArg (MvPolynomial.eval (Sum.elim cS dS)) h0
      rwa [map_zero, hev_D1c] at this
    have hDiff2_zero : Diff2 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGuard2_ne fun f hf ↦ ?_
      dsimp only [Guard2, Diff2] at hf ⊢
      rw [map_mul, eval_rename, hev_D1c] at hf
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, eval_C,
        eval_rename, eval_rename, eval_rename, eval_rename]
      have hf_eq : f = Sum.elim (fun r ↦ f (Sum.inl r)) (fun r ↦ f (Sum.inr r)) := by
        funext s; rcases s with r | r <;> rfl
      rw [hf_eq, Sum.elim_comp_inl, Sum.elim_comp_inr, hev_poly2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2,
        hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3]
      set U' : Fin 3 → K := fun r ↦ f (Sum.inl r)
      set V' : Fin 3 → K := fun r ↦ f (Sum.inr r)
      have hfe := hFE aS U' cS V'
      have hsep := hN1_sep cS V'
      have hD1U := hD1_aS U'; have hN1U := hN1_aS U'
      have hD1c := hD1_aS cS; have hN1c := hN1_aS cS
      have hk'_eq : k' * (D2 aS cS * N1 aS cS) = N2 aS cS * k * D1 aS cS :=
        div_mul_cancel₀ _ (mul_ne_zero hstar_ne.2.2.2.1 hstar_ne.1)
      have hfac_ne : eval U' g * D1 cS V' * D2 aS cS * N1 aS cS ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf))
          hstar_ne.2.2.2.1) hstar_ne.1
      refine mul_left_cancel₀ hfac_ne ?_
      rw [mul_zero]
      rw [hN1U, hD1U] at hfe
      rw [hD1c, hN1c] at hk'_eq
      have h1 : eval cS g * (eval U' g * D1 cS V' * D2 aS cS * eval cS q *
          (N2 U' V' * eval U' q * eval V' p - k' * D2 U' V' * eval U' p * eval V' q)) = 0 := by
        linear_combination
          eval cS g * eval cS q * eval V' p * hfe
          + eval cS g * eval U' g * eval U' p * D2 U' V' * N2 aS cS * hsep
          - eval U' g * D1 cS V' * D2 U' V' * eval U' p * eval V' q * hk'_eq
      rw [hN1c]
      have h2 := (mul_eq_zero.mp h1).resolve_left hgcS_ne
      linear_combination eval cS g * h2
    have h0 := congrArg (MvPolynomial.eval (Sum.elim U V)) hDiff2_zero
    dsimp only [Diff2] at h0
    rw [map_zero, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, eval_C,
      eval_rename, eval_rename, eval_rename, eval_rename,
      hev_poly2 At10 hAt10_not.1 hAt10_not.2.1 hAt10_not.2.2,
      hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3] at h0
    exact sub_eq_zero.mp h0
  -- Helper: `tuple*` variables never hit `w12Sub, w3Sub 0, w3Sub 3`!
  have hren_not (b : Fin 4) (R : MvPolynomial (Fin 3) K) :
      w12Sub ∉ (rename (v12Tuple b) R).vars ∧ w3Sub 0 ∉ (rename (v12Tuple b) R).vars ∧
        w3Sub 3 ∉ (rename (v12Tuple b) R).vars := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
      first
      | exact (v12Tuple_ne_excluded b i).1 hi
      | exact (v12Tuple_ne_excluded b i).2.1 hi
      | exact (v12Tuple_ne_excluded b i).2.2 hi
  -- Step 3: `(4B-rat)` polynomial equations in `MvPolynomial NonTop4 K`!
  have hAt10_rat : C k * At10 * rename tuple0 p * rename tupleM q = Bstar * rename tuple0 q * rename tupleM p := by
    let D1_0M : MvPolynomial NonTop4 K := rename (Sum.elim tuple0 tupleM) P_D1
    have hev_D1_0M (xB x3' x0' xM' : Fin 3 → K) : eval (mkV12 xB x3' x0' xM') D1_0M = D1 x0' xM' := by
      dsimp only [D1_0M]; rw [eval_rename]
      have hc : mkV12 xB x3' x0' xM' ∘ Sum.elim tuple0 tupleM = Sum.elim x0' xM' := by
        funext s; rcases s with i | i <;> simp [mkV12_tuple0, mkV12_tupleM]
      rw [hc]; exact hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3 _ _
    have hD1_0M_ne : D1_0M ≠ 0 := fun h0 ↦ hA11_g0 (by
      have := congrArg (MvPolynomial.eval (mkV12 b0 s3 b0 s3)) h0
      rwa [map_zero, hev_D1_0M] at this)
    have hD1_0M_not : w12Sub ∉ D1_0M.vars ∧ w3Sub 0 ∉ D1_0M.vars ∧ w3Sub 3 ∉ D1_0M.vars := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · intro hm; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        rcases s with i | i
        · first | exact (v12Tuple_ne_excluded 2 i).1 hs | exact (v12Tuple_ne_excluded 2 i).2.1 hs | exact (v12Tuple_ne_excluded 2 i).2.2 hs
        · first | exact (v12Tuple_ne_excluded 3 i).1 hs | exact (v12Tuple_ne_excluded 3 i).2.1 hs | exact (v12Tuple_ne_excluded 3 i).2.2 hs
    have hprod0 : D1_0M * (C k * At10 * rename tuple0 p * rename tupleM q - Bstar * rename tuple0 q * rename tupleM p) = 0 := by
      refine eq_zero_of_eval_mkV12_zero ?_ ?_ ?_ fun xB x3' x0' xM' ↦ ?_
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hD1_0M_not.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp [MvPolynomial.vars_C] at hC
                · exact hAt10_not.1 hA
              · exact (hren_not 2 p).1 h112
            · exact (hren_not 3 q).1 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.1 (hren_not 2 q).1
            · exact (hren_not 3 p).1 h22
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hD1_0M_not.2.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp [MvPolynomial.vars_C] at hC
                · exact hAt10_not.2.1 hA
              · exact (hren_not 2 p).2.1 h112
            · exact (hren_not 3 q).2.1 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.2.1 (hren_not 2 q).2.1
            · exact (hren_not 3 p).2.1 h22
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hD1_0M_not.2.2 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp [MvPolynomial.vars_C] at hC
                · exact hAt10_not.2.2 hA
              · exact (hren_not 2 p).2.2 h112
            · exact (hren_not 3 q).2.2 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.2.2 (hren_not 2 q).2.2
            · exact (hren_not 3 p).2.2 h22
      · rw [map_mul, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, eval_C, hev_D1_0M,
          eval_rename, eval_rename, eval_rename, eval_rename]
        have hc0 : mkV12 xB x3' x0' xM' ∘ tuple0 = x0' := funext fun i ↦ mkV12_tuple0 _ _ _ _ i
        have hcM : mkV12 xB x3' x0' xM' ∘ tupleM = xM' := funext fun i ↦ mkV12_tupleM _ _ _ _ i
        rw [hc0, hcM]
        have h1 := hrat1_R xB x3' x0' xM'
        have h2 := hN1_sep x0' xM'
        linear_combination eval (mkV12 xB x3' x0' xM') At10 * (-h2) - eval x0' q * eval xM' p * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hD1_0M_ne)
  have hAt01_rat : C k' * At01 * rename tuple3 p * rename tupleM q = Bstar * rename tuple3 q * rename tupleM p := by
    let D2_3M : MvPolynomial NonTop4 K := rename (Sum.elim tuple3 tupleM) P_D2
    have hev_D2_3M (xB x3' x0' xM' : Fin 3 → K) : eval (mkV12 xB x3' x0' xM') D2_3M = D2 x3' xM' := by
      dsimp only [D2_3M]; rw [eval_rename]
      have hc : mkV12 xB x3' x0' xM' ∘ Sum.elim tuple3 tupleM = Sum.elim x3' xM' := by
        funext s; rcases s with i | i <;> simp [mkV12_tuple3, mkV12_tupleM]
      rw [hc]; exact hev_poly2 A11 hA11_w12 hA11_y0 hA11_y3 _ _
    have hD2_3M_ne : D2_3M ≠ 0 := fun h0 ↦ hA11_g0 (by
      have := congrArg (MvPolynomial.eval (mkV12 b0 b0 s0 s0)) h0
      rwa [map_zero, hev_D2_3M] at this)
    have hD2_3M_not : w12Sub ∉ D2_3M.vars ∧ w3Sub 0 ∉ D2_3M.vars ∧ w3Sub 3 ∉ D2_3M.vars := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · intro hm; obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        rcases s with i | i
        · first | exact (v12Tuple_ne_excluded 1 i).1 hs | exact (v12Tuple_ne_excluded 1 i).2.1 hs | exact (v12Tuple_ne_excluded 1 i).2.2 hs
        · first | exact (v12Tuple_ne_excluded 3 i).1 hs | exact (v12Tuple_ne_excluded 3 i).2.1 hs | exact (v12Tuple_ne_excluded 3 i).2.2 hs
    have hprod0 : D2_3M * (C k' * At01 * rename tuple3 p * rename tupleM q - Bstar * rename tuple3 q * rename tupleM p) = 0 := by
      refine eq_zero_of_eval_mkV12_zero ?_ ?_ ?_ fun xB x3' x0' xM' ↦ ?_
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hD2_3M_not.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp [MvPolynomial.vars_C] at hC
                · exact hAt01_not.1 hA
              · exact (hren_not 1 p).1 h112
            · exact (hren_not 3 q).1 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.1 (hren_not 1 q).1
            · exact (hren_not 3 p).1 h22
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hD2_3M_not.2.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp [MvPolynomial.vars_C] at hC
                · exact hAt01_not.2.1 hA
              · exact (hren_not 1 p).2.1 h112
            · exact (hren_not 3 q).2.1 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.2.1 (hren_not 1 q).2.1
            · exact (hren_not 3 p).2.1 h22
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hD2_3M_not.2.2 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp [MvPolynomial.vars_C] at hC
                · exact hAt01_not.2.2 hA
              · exact (hren_not 1 p).2.2 h112
            · exact (hren_not 3 q).2.2 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.2.2 (hren_not 1 q).2.2
            · exact (hren_not 3 p).2.2 h22
      · rw [map_mul, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, eval_C, hev_D2_3M,
          eval_rename, eval_rename, eval_rename, eval_rename]
        have hc3 : mkV12 xB x3' x0' xM' ∘ tuple3 = x3' := funext fun i ↦ mkV12_tuple3 _ _ _ _ i
        have hcM : mkV12 xB x3' x0' xM' ∘ tupleM = xM' := funext fun i ↦ mkV12_tupleM _ _ _ _ i
        rw [hc3, hcM]
        have h1 := hrat2_R xB x3' x0' xM'
        have h2 := hN2_sep x3' xM'
        linear_combination eval (mkV12 xB x3' x0' xM') At01 * (-h2) - eval x3' q * eval xM' p * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hD2_3M_ne)
  have hA11_rat : C (k * k') * A11 * rename tupleBot p * rename tupleM q = Bstar * rename tupleBot q * rename tupleM p := by
    let G_B3 : MvPolynomial NonTop4 K := rename (Sum.elim tupleBot tuple3) P_D1 * rename tuple3 q
    have hev_GB3 (xB x3' x0' xM' : Fin 3 → K) : eval (mkV12 xB x3' x0' xM') G_B3 = D1 xB x3' * eval x3' q := by
      dsimp only [G_B3]; rw [map_mul, eval_rename, eval_rename]
      have hc1 : mkV12 xB x3' x0' xM' ∘ Sum.elim tupleBot tuple3 = Sum.elim xB x3' := by
        funext s; rcases s with i | i <;> simp [mkV12_tupleBot, mkV12_tuple3]
      have hc3 : mkV12 xB x3' x0' xM' ∘ tuple3 = x3' := funext fun i ↦ mkV12_tuple3 _ _ _ _ i
      rw [hc1, hc3, hev_poly1 A11 hA11_w12 hA11_y0 hA11_y3]
    have hGB3_ne : G_B3 ≠ 0 := fun h0 ↦ mul_ne_zero hstar_ne.2.1 hqcS_ne (by
      have := congrArg (MvPolynomial.eval (mkV12 aS cS s0 m0)) h0
      rwa [map_zero, hev_GB3] at this)
    have hGB3_not : w12Sub ∉ G_B3.vars ∧ w3Sub 0 ∉ G_B3.vars ∧ w3Sub 3 ∉ G_B3.vars := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h1)
          rcases s with i | i
          · first | exact (v12Tuple_ne_excluded 0 i).1 hs | exact (v12Tuple_ne_excluded 0 i).2.1 hs | exact (v12Tuple_ne_excluded 0 i).2.2 hs
          · first | exact (v12Tuple_ne_excluded 1 i).1 hs | exact (v12Tuple_ne_excluded 1 i).2.1 hs | exact (v12Tuple_ne_excluded 1 i).2.2 hs
        · first | exact (hren_not 1 q).1 h2 | exact (hren_not 1 q).2.1 h2 | exact (hren_not 1 q).2.2 h2
    have hprod0 : G_B3 * (C (k * k') * A11 * rename tupleBot p * rename tupleM q - Bstar * rename tupleBot q * rename tupleM p) = 0 := by
      refine eq_zero_of_eval_mkV12_zero ?_ ?_ ?_ fun xB x3' x0' xM' ↦ ?_
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hGB3_not.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp only [MvPolynomial.vars_C] at hC; exact Finset.notMem_empty _ hC
                · exact hA11_w12 hA
              · exact (hren_not 0 p).1 h112
            · exact (hren_not 3 q).1 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.1 (hren_not 0 q).1
            · exact (hren_not 3 p).1 h22
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hGB3_not.2.1 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp only [MvPolynomial.vars_C] at hC; exact Finset.notMem_empty _ hC
                · exact hA11_y0 hA
              · exact (hren_not 0 p).2.1 h112
            · exact (hren_not 3 q).2.1 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.2.1 (hren_not 0 q).2.1
            · exact (hren_not 3 p).2.1 h22
      · intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · exact hGB3_not.2.2 h1
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h2) with ha | hb
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with h11 | h12
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with hC | hA
                · simp only [MvPolynomial.vars_C] at hC; exact Finset.notMem_empty _ hC
                · exact hA11_y3 hA
              · exact (hren_not 0 p).2.2 h112
            · exact (hren_not 3 q).2.2 h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb) with h21 | h22
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h21)).elim hBstar_not.2.2 (hren_not 0 q).2.2
            · exact (hren_not 3 p).2.2 h22
      · simp only [map_mul, map_sub, eval_C, hev_GB3, eval_rename]
        have hcB : mkV12 xB x3' x0' xM' ∘ tupleBot = xB := funext fun i ↦ mkV12_tupleBot _ _ _ _ i
        have hc3 : mkV12 xB x3' x0' xM' ∘ tuple3 = x3' := funext fun i ↦ mkV12_tuple3 _ _ _ _ i
        have hcM : mkV12 xB x3' x0' xM' ∘ tupleM = xM' := funext fun i ↦ mkV12_tupleM _ _ _ _ i
        rw [hcB, hcM]
        have h1 := hrat1_L xB x3' x0' xM'
        have h2 := hN1_sep xB x3'
        have h3 := congrArg (MvPolynomial.eval (mkV12 xB x3' x0' xM')) hAt01_rat
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, eval_C,
          eval_rename, eval_rename, eval_rename, eval_rename, hc3, hcM] at h3
        linear_combination
          k' * eval (mkV12 xB x3' x0' xM') A11 * eval xM' q * (-h2)
          + D1 xB x3' * eval xB q * h3
          - k' * eval xB q * eval x3' p * eval xM' q * h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hGB3_ne)
  exact ⟨{
    toTopB0Data := d,
    Bstar := Bstar, A11 := A11, At10 := At10, At01 := At01, At11 := At11,
    hBhat_eq := hBhat_eq, hA_nf := hA_nf,
    hBstar_ne := hBstar_ne, hA11_ne := hA11_ne, hAt10_ne := hAt10_ne, hAt01_ne := hAt01_ne,
    hBstar_not := hBstar_not, hA11_not := ⟨hA11_w12, hA11_y0, hA11_y3⟩,
    hAt10_not := hAt10_not, hAt01_not := hAt01_not, hAt11_not := hAt11_not,
    hBstar_deg := hBstar_deg, hA11_deg := hA11_deg, hAt10_deg := hAt10_deg,
    hAt01_deg := hAt01_deg, hAt11_deg := hAt11_deg,
    p := p, q := q, k := k, k' := k',
    hp_ne := hp_ne, hq_ne := hq_ne, hk_ne := hk_ne, hk'_ne := hk'_ne,
    hrel := hrel, hp_deg := hp_deg, hq_deg := hq_deg,
    hAt10_rat := hAt10_rat, hAt01_rat := hAt01_rat, hA11_rat := hA11_rat }⟩

/-! ## Section 2. Elimination of Subcase 4B-2, `f` Non-Constant (`false_of_case4B_nonconst`) -/

/-- `w12` vertex of `L₄'`. -/
def w12L4V : InitialVertex 4 := lowerInitSub 4 w12Sub

private theorem w12L4V_ne_a04V : w12L4V ≠ a04V := by decide

private theorem case4B_lower_coords :
    lowerInitSub 0 w12Sub = u5V ∧ lowerInitSub 0 (w3Sub 0) = a01V ∧ lowerInitSub 0 (w3Sub 3) = a04V ∧
    lowerInitSub 1 w12Sub = u5V ∧ lowerInitSub 1 (w3Sub 0) = a01V ∧ lowerInitSub 1 (w3Sub 3) = a14V ∧
    lowerInitSub 4 (w3Sub 0) = a04V ∧ lowerInitSub 4 (w3Sub 3) = a34V ∧
    upperInitMap 1 w12Sub = a04V ∧ upperInitMap 2 w12Sub = a04V ∧
    upperInitMap 2 (tuple3 2) = a01V ∧ upperInitMap 2 (tupleBot 2) = u5V ∧
    lowerInitSub 4 (tuple3 2) = u5V := by decide

private theorem u5V_disjoint_4B :
    u5V ≠ a04V ∧ u5V ≠ a01V ∧ u5V ≠ a14V ∧ u5V ≠ a34V ∧ u5V ≠ w12L4V ∧ u5V ≠ v01011 ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → upperInitMap 1 u ≠ u5V) ∧
    (∀ u : NonTop4, lowerInitSub 2 u ≠ u5V) ∧
    (∀ u : NonTop4, lowerInitSub 3 u ≠ u5V) ∧
    (∀ u : NonTop4, u ≠ w12Sub → lowerInitSub 0 u ≠ u5V ∧ lowerInitSub 1 u ≠ u5V) ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → u ≠ tupleBot 2 → upperInitMap 2 u ≠ u5V) ∧
    (∀ u : NonTop4, u ≠ tuple3 2 → lowerInitSub 4 u ≠ u5V) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide,
    fun u h ↦ ⟨by revert u h; decide, by revert u h; decide⟩,
    by decide, by decide⟩

private theorem a01V_disjoint_4B :
    a01V ≠ a04V ∧ a01V ≠ a14V ∧ a01V ≠ a34V ∧ a01V ≠ w12L4V ∧ a01V ≠ u5V ∧ a01V ≠ v01011 ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → upperInitMap 1 u ≠ a01V) ∧
    (∀ u : NonTop4, lowerInitSub 2 u ≠ a01V ∧ lowerInitSub 3 u ≠ a01V ∧ lowerInitSub 4 u ≠ a01V) ∧
    (∀ u : NonTop4, u ≠ w3Sub 0 → lowerInitSub 0 u ≠ a01V ∧ lowerInitSub 1 u ≠ a01V) ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → u ≠ tuple3 2 → upperInitMap 2 u ≠ a01V) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide,
    fun u ↦ ⟨by revert u; decide, by revert u; decide, by revert u; decide⟩,
    fun u h ↦ ⟨by revert u h; decide, by revert u h; decide⟩,
    by decide⟩

private theorem edgeY5_2_13_props :
    (∀ u : NonTop4, lowerInitSub 1 u = edgeY5 2 1 (by decide) ↔ u = upSlot 1 2) ∧
    (∀ u : NonTop4, lowerInitSub 3 u = edgeY5 2 3 (by decide) ↔ u = upSlot 3 2) ∧
    upSlot 2 1 = w3Sub 1 ∧ upSlot 2 3 = w3Sub 2 ∧
    (∀ u : NonTop4, Cube.weight u.1 ≤ 2 → u ≠ w12Sub → upperInitMap 2 u ≠ a04V) := by decide

/-- **Lemma 2.1:** Under `Case4BData Q`, `y ∤ q` and `z ∤ q` (`evalZeroVar 1 c.q ≠ 0` and
`evalZeroVar 2 c.q ≠ 0`), derived directly from `(4B-rat)` and Theorem 3 (`y₁, y₂ ∤ Bhat`). -/
theorem case4B_evalZeroVar_q_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q) :
    evalZeroVar 1 c.q ≠ 0 ∧ evalZeroVar 2 c.q ≠ 0 := by
  let d : TopB0Data Q := c.toTopB0Data
  have hgen (i : Fin 3) (v : NonTop4) (htM : tupleM i = v) (hv_ne_w12 : v ≠ w12Sub)
      (hv_not_t0 : ∀ j : Fin 3, tuple0 j ≠ v)
      (hBhat_v : evalZeroVar v d.Bhat ≠ 0) :
      evalZeroVar i c.q ≠ 0 := by
    intro hq0
    have hq_fac : c.q = X i * pderiv i c.q := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (c.hq_deg i)
      rwa [hq0, add_zero] at hdec
    have hp0_ne : evalZeroVar i c.p ≠ 0 := by
      intro hp0
      have hp_fac : c.p = X i * pderiv i c.p := by
        have hdec := eq_X_mul_pderiv_add_evalZeroVar (c.hp_deg i)
        rwa [hp0, add_zero] at hdec
      exact (irreducible_X_mv (K := K) i).not_isUnit (c.hrel ⟨_, hp_fac⟩ ⟨_, hq_fac⟩)
    have hev := congrArg (evalZeroVar v) c.hAt10_rat
    have hqM0 : evalZeroVar v (rename tupleM c.q) = 0 := by
      rw [hq_fac, map_mul, rename_X, htM, map_mul, evalZeroVar_X_self, zero_mul]
    have hq0_fix : evalZeroVar v (rename tuple0 c.q) = rename tuple0 c.q :=
      evalZeroVar_eq_self_of_notMem_vars fun hm ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        exact hv_not_t0 j hj
    have hpM_eq : evalZeroVar v (rename tupleM c.p) = rename tupleM (evalZeroVar i c.p) := by
      have hdec := eq_X_mul_pderiv_add_evalZeroVar (c.hp_deg i)
      conv_lhs => rw [hdec]
      rw [map_add, map_mul, rename_X, htM, map_add, map_mul, evalZeroVar_X_self, zero_mul, zero_add]
      exact evalZeroVar_eq_self_of_notMem_vars fun hm ↦ by
        obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        have hji : j = i := tupleM_injective (hje.trans htM.symm)
        exact notMem_vars_evalZeroVar i c.p (hji ▸ hj)
    simp only [map_mul, hqM0, mul_zero, hq0_fix, hpM_eq] at hev
    have hq0_ne : rename tuple0 c.q ≠ 0 := fun h0 ↦
      c.hq_ne (rename_injective _ tuple0_injective (h0.trans (map_zero _).symm))
    have hpM_ne : rename tupleM (evalZeroVar i c.p) ≠ 0 := fun h0 ↦
      hp0_ne (rename_injective _ tupleM_injective (h0.trans (map_zero _).symm))
    have hBstar0 : evalZeroVar v c.Bstar = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hev.symm).resolve_right hpM_ne)).resolve_right hq0_ne
    apply hBhat_v
    rw [c.hBhat_eq, map_mul, hBstar0, mul_zero]
  exact ⟨hgen 1 (w3Sub 2) (by decide) (by decide) (by decide) d.hBhat_y2_ne,
    hgen 2 (w3Sub 1) (by decide) (by decide) (by decide) d.hBhat_y1_ne⟩

/-- Cleared numerator of `eval (upperProf Q a 2) F` for multiaffine `F ∈ K[V₁₂]`:
equals `A(L₁') * A(L₃') * eval (upperProf Q a 2) F` whenever `A(L₁') ≠ 0` and `A(L₃') ≠ 0`. -/
def numU2_V12 {Q : MvPolynomial (Vertex 4) K} (F : MvPolynomial NonTop4 K) :
    MvPolynomial (InitialVertex 4) K :=
  lowerA4 (polyFn Q) 1 * lowerA4 (polyFn Q) 3 *
    rename (upperInitMap 2) (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F)) -
  lowerB4 (polyFn Q) 1 * lowerA4 (polyFn Q) 3 *
    rename (upperInitMap 2) (pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) F)) -
  lowerA4 (polyFn Q) 1 * lowerB4 (polyFn Q) 3 *
    rename (upperInitMap 2) (evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) F)) +
  lowerB4 (polyFn Q) 1 * lowerB4 (polyFn Q) 3 *
    rename (upperInitMap 2) (pderiv (w3Sub 1) (pderiv (w3Sub 2) F))

theorem eval_numU2_V12 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_y0 : w3Sub 0 ∉ F.vars) (hF_y3 : w3Sub 3 ∉ F.vars)
    (a : InitialData 4 K)
    (hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
    eval a (numU2_V12 (Q := Q) F) =
      eval (a ∘ lowerInitSub 1) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
        eval (upperProf Q a 2) F := by
  have hMA := d.hyp.cand.multiAffine
  have hle2_aux (R : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ R.vars) (h1 : w3Sub 1 ∉ R.vars)
      (h2 : w3Sub 2 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
      ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
    by_contra hgt
    have hw3 : Cube.weight u.1 = 3 := by
      have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
    rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
      v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3 with rfl | rfl | rfl | rfl
    · exact h0 hu
    · exact h1 hu
    · exact h2 hu
    · exact h3 hu
  have h00_le2 := hle2_aux (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F))
    (fun h ↦ hF_y0 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h)))
    (notMem_vars_evalZeroVar _ _)
    (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ h))
    (fun h ↦ hF_y3 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h)))
  have h10_le2 := hle2_aux (pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) F))
    (fun h ↦ hF_y0 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h)))
    (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hFdeg _)))
    (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ h))
    (fun h ↦ hF_y3 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h)))
  have h01_le2 := hle2_aux (evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) F))
    (fun h ↦ hF_y0 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h)))
    (notMem_vars_evalZeroVar _ _)
    (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_evalZeroVar_subset _ _ h))
    (fun h ↦ hF_y3 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h)))
  have h11_le2 := hle2_aux (pderiv (w3Sub 1) (pderiv (w3Sub 2) F))
    (fun h ↦ hF_y0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h)))
    (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hFdeg _)))
    (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_pderiv_sub _ _ h))
    (fun h ↦ hF_y3 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h)))
  have hF_dec : F = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) F) +
      X (w3Sub 1) * pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) F) +
      X (w3Sub 2) * evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) F) +
      X (w3Sub 1) * X (w3Sub 2) * pderiv (w3Sub 1) (pderiv (w3Sub 2) F) := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (hFdeg (w3Sub 2))
    have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) (w3Sub 1) F).trans (hFdeg (w3Sub 1)))
    have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 2) (w3Sub 1) F).trans (hFdeg (w3Sub 1)))
    rw [h2, h3] at h1; linear_combination h1
  have hy1 : upperProf Q a 2 (w3Sub 1) = lowerZ Q id a 1 := by
    rw [← edgeY5_2_13_props.2.2.1]; exact upperProf_upSlot Q a (by decide)
  have hy2 : upperProf Q a 2 (w3Sub 2) = lowerZ Q id a 3 := by
    rw [← edgeY5_2_13_props.2.2.2.1]; exact upperProf_upSlot Q a (by decide)
  conv_rhs => rw [hF_dec]
  simp only [numU2_V12, map_add, map_sub, map_mul, eval_X, hy1, hy2,
    lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
    eval_rename_upperInitMap Q a 2 h00_le2, eval_rename_upperInitMap Q a 2 h10_le2,
    eval_rename_upperInitMap Q a 2 h01_le2, eval_rename_upperInitMap Q a 2 h11_le2,
    eval_rename, lowerZ_id_eq hMA]
  field_simp [hA1, hA3]; ring

theorem notMem_a04V_numU2_V12 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_w12 : w12Sub ∉ F.vars) (hF_y0 : w3Sub 0 ∉ F.vars) (hF_y3 : w3Sub 3 ∉ F.vars) :
    a04V ∉ (numU2_V12 (Q := Q) F).vars := by
  have hMA := d.hyp.cand.multiAffine
  have hL_not (m : Fin 5) (hm : m = 1 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      a04V ∉ (rename (lowerInitSub m) R).vars := fun h ↦ by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
    exact a04_not_L123 m (by rcases hm with rfl | rfl <;> tauto) u hu
  have hU_not (R : MvPolynomial NonTop4 K)
      (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h1 : w3Sub 1 ∉ R.vars)
      (h2 : w3Sub 2 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
      a04V ∉ (rename (upperInitMap 2) R).vars := fun h ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
    have hw : Cube.weight u.1 ≤ 2 := by
      by_contra hgt
      have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3 with rfl | rfl | rfl | rfl
      · exact h0 hu
      · exact h1 hu
      · exact h2 hu
      · exact h3 hu
    exact edgeY5_2_13_props.2.2.2.2 u hw (fun e ↦ h12 (e ▸ hu)) heq
  have hnot_sub (P R : MvPolynomial (InitialVertex 4) K) (h1 : a04V ∉ P.vars) (h2 : a04V ∉ R.vars) :
      a04V ∉ (P - R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h)).elim h1 h2
  have hnot_add (P R : MvPolynomial (InitialVertex 4) K) (h1 : a04V ∉ P.vars) (h2 : a04V ∉ R.vars) :
      a04V ∉ (P + R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h)).elim h1 h2
  have hnot_mul (P R : MvPolynomial (InitialVertex 4) K) (h1 : a04V ∉ P.vars) (h2 : a04V ∉ R.vars) :
      a04V ∉ (P * R).vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim h1 h2
  dsimp only [numU2_V12]
  rw [lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA,
    lowerB4_eq_rename_topBSub hMA, lowerB4_eq_rename_topBSub hMA]
  refine hnot_add _ _ (hnot_sub _ _ (hnot_sub _ _ ?_ ?_) ?_) ?_
  · refine hnot_mul _ _ (hnot_mul _ _ (hL_not 1 (Or.inl rfl) _) (hL_not 3 (Or.inr rfl) _)) (hU_not _
      (fun h ↦ hF_w12 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h)))
      (fun h ↦ hF_y0 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h)))
      (notMem_vars_evalZeroVar _ _)
      (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ h))
      (fun h ↦ hF_y3 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h))))
  · refine hnot_mul _ _ (hnot_mul _ _ (hL_not 1 (Or.inl rfl) _) (hL_not 3 (Or.inr rfl) _)) (hU_not _
      (fun h ↦ hF_w12 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h)))
      (fun h ↦ hF_y0 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h)))
      (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hFdeg _)))
      (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ h))
      (fun h ↦ hF_y3 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h))))
  · refine hnot_mul _ _ (hnot_mul _ _ (hL_not 1 (Or.inl rfl) _) (hL_not 3 (Or.inr rfl) _)) (hU_not _
      (fun h ↦ hF_w12 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h)))
      (fun h ↦ hF_y0 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h)))
      (notMem_vars_evalZeroVar _ _)
      (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_evalZeroVar_subset _ _ h))
      (fun h ↦ hF_y3 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h))))
  · refine hnot_mul _ _ (hnot_mul _ _ (hL_not 1 (Or.inl rfl) _) (hL_not 3 (Or.inr rfl) _)) (hU_not _
      (fun h ↦ hF_w12 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h)))
      (fun h ↦ hF_y0 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h)))
      (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hFdeg _)))
      (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_pderiv_sub _ _ h))
      (fun h ↦ hF_y3 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h))))

theorem numU2_V12_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F : MvPolynomial NonTop4 K} (hFne : F ≠ 0)
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_w12 : w12Sub ∉ F.vars) (hF_y0 : w3Sub 0 ∉ F.vars) (hF_y3 : w3Sub 3 ∉ F.vars) :
    numU2_V12 (Q := Q) F ≠ 0 := by
  classical
  intro h0
  have hMA := d.hyp.cand.multiAffine
  have hA13_ne : lowerA4 (polyFn Q) 1 * lowerA4 (polyFn Q) 3 ≠ 0 := by
    rw [lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA]
    exact mul_ne_zero
      (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 1) (h.trans (map_zero _).symm)))
      (fun h ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h.trans (map_zero _).symm)))
  have hvan (a : InitialData 4 K) (ha : eval a (lowerA4 (polyFn Q) 1 * lowerA4 (polyFn Q) 3) ≠ 0) :
      eval (upperProf Q a 2) F = 0 := by
    rw [map_mul, lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename] at ha
    have hev := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_numU2_V12 d hFdeg hF_y0 hF_y3 a (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)] at hev
    exact (mul_eq_zero.mp hev).resolve_left ha
  have hW_ne (k : Fin 5) (hk : k ≠ 2) :
      rename (id ∘ lowerInitSub k) (wronskianSub Q (upSlot k 2)) ≠ 0 := fun h ↦
    wronskianSub_ne_zero_of_topB0 d.hyp (upSlot k 2)
      (rename_injective _ (lowerInitSub_injective k) (h.trans (map_zero _).symm))
  have hpeel1 := peel_mobius_slot (α := Unit) (φ := id) (k := 1)
    (e := edgeY5 2 1 (by decide)) (s := upSlot 1 2) (u_slot := w3Sub 1) (Target := F)
    (G := lowerA4 (polyFn Q) 1 * lowerA4 (polyFn Q) 3) hMA
    edgeY5_2_13_props.1 (hW_ne 1 (by decide)) hA13_ne
    (fun _ a ↦ upperProf Q a 2)
    (fun _ a t _ ↦ by
      rw [upperProf_update_edgeY5 hMA (r := 2) (k := 1) (by decide) a t, edgeY5_2_13_props.2.2.1,
        Function.comp_id])
    (fun a ha _ ↦ hvan a ha)
  obtain ⟨G₁, hG₁_ne, hG₁⟩ := hpeel1
  have hpeel2 := peel_mobius_slot (α := K) (φ := id) (k := 3)
    (e := edgeY5 2 3 (by decide)) (s := upSlot 3 2) (u_slot := w3Sub 2) (Target := F)
    (G := G₁) hMA
    edgeY5_2_13_props.2.1 (hW_ne 3 (by decide)) hG₁_ne
    (fun z₁ a ↦ update (upperProf Q a 2) (w3Sub 1) z₁)
    (fun z₁ a t _ ↦ by
      rw [upperProf_update_edgeY5 hMA (r := 2) (k := 3) (by decide) a t, edgeY5_2_13_props.2.2.2.1,
        Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 1), Function.comp_id])
    (fun a ha z₁ ↦ hG₁ a ha () z₁)
  obtain ⟨G₂, hG₂_ne, hG₂⟩ := hpeel2
  apply hFne
  refine zero_dvd_iff.mp (dvd_of_dvd_evalW3_forall hFdeg fun z ↦ zero_dvd_iff.mpr ?_)
  have hren0 : rename (upperInitMap 2) (evalW3 z F) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG₂_ne fun a ha ↦ ?_
    rw [eval_rename, eval_evalW3]
    have h1 := hG₂ a ha (z 1) (z 2)
    have heq : eval (updW3 (a ∘ upperInitMap 2) z) F =
        eval (update (update (upperProf Q a 2) (w3Sub 1) (z 1)) (w3Sub 2) (z 2)) F := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
        have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
        rw [updW3_of_le2 _ _ u hw, update_of_ne hne2, update_of_ne hne1]
        have hlt := upperInitMap_weight_lt4 2 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 2 u hw]
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3 with rfl | rfl | rfl | rfl
        · exact absurd hu hF_y0
        · simp [updW3, (by decide : w3Sub 1 ≠ w3Sub 0), (by decide : w3Sub 1 ≠ w3Sub 2), (by decide : w3Sub 1 ≠ w3Sub 3)]
        · simp [updW3, (by decide : w3Sub 2 ≠ w3Sub 0), (by decide : w3Sub 2 ≠ w3Sub 1), (by decide : w3Sub 2 ≠ w3Sub 3)]
        · exact absurd hu hF_y3
    rw [heq]; exact h1
  let S := {u : NonTop4 // u ∈ (evalW3 z F).vars}
  obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := evalW3 z F)
    (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hinjS : Injective (fun u : S ↦ upperInitMap 2 u.1) := fun a b hab ↦
    Subtype.ext (upperInitMap_inj_on_le2 2 a.1 b.1
      (vars_evalW3_le2 z F a.1 a.2) (vars_evalW3_le2 z F b.1 b.2) hab)
  rw [← hF', rename_rename] at hren0
  rw [← hF', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]

/-- **Möbius Injectivity on `Fin 3`:** If `p, q : MvPolynomial (Fin 3) K` are multiaffine in variable `i`
and their `i`-Wronskian `q * ∂_i p - p * ∂_i q` is nonzero at `v`, then `t ↦ p(v[i:=t]) / q(v[i:=t])`
is injective where `q(v[i:=t]) ≠ 0`! -/
theorem mobius_fin3_injective [Infinite K] {p q : MvPolynomial (Fin 3) K} (i : Fin 3)
    (hp : p.degreeOf i ≤ 1) (hq : q.degreeOf i ≤ 1) (v : Fin 3 → K)
    (hW : eval v (q * pderiv i p - p * pderiv i q) ≠ 0)
    {t₁ t₂ : K} (hq1 : eval (update v i t₁) q ≠ 0) (hq2 : eval (update v i t₂) q ≠ 0)
    (heq : eval (update v i t₁) p / eval (update v i t₁) q =
      eval (update v i t₂) p / eval (update v i t₂) q) :
    t₁ = t₂ := by
  have hp_lin (t : K) : eval (update v i t) p =
      eval (update v i 0) p + t * eval v (pderiv i p) := by
    have h1 := eval_update_linear hp v t
    rwa [eval_evalZeroVar] at h1
  have hq_lin (t : K) : eval (update v i t) q =
      eval (update v i 0) q + t * eval v (pderiv i q) := by
    have h1 := eval_update_linear hq v t
    rwa [eval_evalZeroVar] at h1
  have hdet : eval (update v i 0) q * eval v (pderiv i p) -
      eval (update v i 0) p * eval v (pderiv i q) ≠ 0 := by
    have hpv := hp_lin (v i); rw [update_eq_self] at hpv
    have hqv := hq_lin (v i); rw [update_eq_self] at hqv
    rw [map_sub, map_mul, map_mul, hpv, hqv] at hW
    convert hW using 1; ring
  have hcross : eval (update v i t₁) p * eval (update v i t₂) q =
      eval (update v i t₂) p * eval (update v i t₁) q := by
    have h1 := congrArg (· * (eval (update v i t₁) q * eval (update v i t₂) q)) heq
    field_simp [hq1, hq2] at h1; linear_combination h1
  rw [hp_lin t₁, hp_lin t₂, hq_lin t₁, hq_lin t₂] at hcross
  have hfac : (t₁ - t₂) * (eval (update v i 0) q * eval v (pderiv i p) -
      eval (update v i 0) p * eval v (pderiv i q)) = 0 := by linear_combination hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hdet)

theorem exists_two_distinct_mobius_vals [Infinite K] {p q : MvPolynomial (Fin 3) K} (i : Fin 3)
    (hp : p.degreeOf i ≤ 1) (hq : q.degreeOf i ≤ 1) (v : Fin 3 → K)
    (hW : eval v (q * pderiv i p - p * pderiv i q) ≠ 0) (bad : Finset K) :
    ∃ t₁ t₂ : K, t₁ ∉ bad ∧ t₂ ∉ bad ∧
      eval (update v i t₁) p ≠ 0 ∧ eval (update v i t₁) q ≠ 0 ∧
      eval (update v i t₂) p ≠ 0 ∧ eval (update v i t₂) q ≠ 0 ∧
      eval (update v i t₁) p / eval (update v i t₁) q ≠
        eval (update v i t₂) p / eval (update v i t₂) q := by
  letI : DecidableEq K := Classical.decEq K
  have hp_ne : polyInVar i v p ≠ 0 := fun h0 ↦ by
    have hp0 : eval (update v i 0) p = 0 := by rw [← eval_polyInVar, h0, Polynomial.eval_zero]
    have hp1 : eval (update v i 1) p = 0 := by rw [← eval_polyInVar, h0, Polynomial.eval_zero]
    have hlin := eval_update_linear hp v 1
    rw [hp1, eval_evalZeroVar, hp0, zero_add, one_mul] at hlin
    have hlinv := eval_update_linear hp v (v i)
    rw [update_eq_self, eval_evalZeroVar, hp0, ← hlin, mul_zero, add_zero] at hlinv
    rw [map_sub, map_mul, map_mul, hlinv, ← hlin, mul_zero, zero_mul, sub_self] at hW
    exact hW rfl
  have hq_ne : polyInVar i v q ≠ 0 := fun h0 ↦ by
    have hq0 : eval (update v i 0) q = 0 := by rw [← eval_polyInVar, h0, Polynomial.eval_zero]
    have hq1 : eval (update v i 1) q = 0 := by rw [← eval_polyInVar, h0, Polynomial.eval_zero]
    have hlin := eval_update_linear hq v 1
    rw [hq1, eval_evalZeroVar, hq0, zero_add, one_mul] at hlin
    have hlinv := eval_update_linear hq v (v i)
    rw [update_eq_self, eval_evalZeroVar, hq0, ← hlin, mul_zero, add_zero] at hlinv
    rw [map_sub, map_mul, map_mul, hlinv, ← hlin, mul_zero, zero_mul, sub_self] at hW
    exact hW rfl
  let bad' : Finset K := bad ∪ (polyInVar i v p).roots.toFinset ∪ (polyInVar i v q).roots.toFinset
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad'
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad')
  have ht₂_ne : t₂ ≠ t₁ := fun h ↦ ht₂ (Finset.mem_insert.mpr (Or.inl h))
  have ht₂' : t₂ ∉ bad' := fun h ↦ ht₂ (Finset.mem_insert.mpr (Or.inr h))
  have hgood (t : K) (ht : t ∉ bad') :
      t ∉ bad ∧ eval (update v i t) p ≠ 0 ∧ eval (update v i t) q ≠ 0 := by
    refine ⟨fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ h)), ?_, ?_⟩
    · intro h0; apply ht
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr ?_)))
      rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h0
    · intro h0; apply ht
      refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr ?_))
      rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h0
  obtain ⟨hb1, hp1, hq1⟩ := hgood t₁ ht₁
  obtain ⟨hb2, hp2, hq2⟩ := hgood t₂ ht₂'
  exact ⟨t₁, t₂, hb1, hb2, hp1, hq1, hp2, hq2,
    fun heq ↦ ht₂_ne (mobius_fin3_injective i hp hq v hW hq1 hq2 heq).symm⟩

/-- **Exact `a04V = ε → 0` Limit Identity `E⁻¹(U₁') = E⁻¹(U₂')` for Case 4B:**
Under `Case4BData d`, for any `a : InitialData 4 K` with `a a04V = 0` avoiding the explicit
denominators, `E⁻¹(U₁') = E⁻¹(U₂')` where `dotZ₄` has already cancelled identically from `E⁻¹(U₁')`! -/
theorem case4B_Einv_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q) (a : InitialData 4 K)
    (ha04 : a a04V = 0)
    (ha01 : a a01V ≠ 0) (hu5 : a u5V ≠ 0) (ha34 : a a34V ≠ 0) (hw12L4 : a w12L4V ≠ 0)
    (hAt10_L0 : eval (a ∘ lowerInitSub 0) c.At10 ≠ 0)
    (hAt01_L4 : eval (a ∘ lowerInitSub 4) c.At01 ≠ 0)
    (hBstar_L0 : eval (a ∘ lowerInitSub 0) c.Bstar ≠ 0)
    (hBstar_L4 : eval (a ∘ lowerInitSub 4) c.Bstar ≠ 0)
    (hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0)
    (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
    (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
    (hBU1 : eval (upperProf Q a 1) c.Bstar ≠ 0)
    (hBU2 : eval (upperProf Q a 2) c.Bstar ≠ 0)
    (hpU1_0 : eval (upperProf Q a 1 ∘ tuple0) c.p ≠ 0)
    (hpU1_3 : eval (upperProf Q a 1 ∘ tuple3) c.p ≠ 0)
    (hpU1_B : eval (upperProf Q a 1 ∘ tupleBot) c.p ≠ 0)
    (hqU1_M : eval (upperProf Q a 1 ∘ tupleM) c.q ≠ 0)
    (hqU1_B : eval (upperProf Q a 1 ∘ tupleBot) c.q ≠ 0)
    (hpU2_0 : eval (upperProf Q a 2 ∘ tuple0) c.p ≠ 0)
    (hpU2_3 : eval (upperProf Q a 2 ∘ tuple3) c.p ≠ 0)
    (hpU2_B : eval (upperProf Q a 2 ∘ tupleBot) c.p ≠ 0)
    (hqU2_M : eval (upperProf Q a 2 ∘ tupleM) c.q ≠ 0)
    (hpL0_M : eval (a ∘ lowerInitSub 0 ∘ tupleM) c.p ≠ 0)
    (hqL0_0 : eval (a ∘ lowerInitSub 0 ∘ tuple0) c.q ≠ 0)
    (hpL4_M : eval (a ∘ lowerInitSub 4 ∘ tupleM) c.p ≠ 0)
    (hqL4_3 : eval (a ∘ lowerInitSub 4 ∘ tuple3) c.q ≠ 0) :
    let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q;
    let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t;
    let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t;
    -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3)) =
      fval (uP 2 tupleM) / fval (uP 2 tuple0) * (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) +
      fval (uP 2 tupleM) / fval (uP 2 tuple3) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) +
      fval (uP 2 tupleM) / fval (uP 2 tupleBot) *
        (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) := by
  letI : DecidableEq K := Classical.decEq K
  let d : TopB0Data Q := c.toTopB0Data
  have hMA := d.hyp.cand.multiAffine
  let aε (ε : K) : InitialData 4 K := update a a04V ε
  have hupd0 : aε 0 = a := by dsimp only [aε]; rw [← ha04, update_eq_self]
  -- `L₁', L₂', L₃'` do not contain `a04V`, so `z_1, z_2, z_3` are constant in `ε`:
  have hL123_fix (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
      aε ε ∘ lowerInitSub m = a ∘ lowerInitSub m := by
    funext u; dsimp only [Function.comp_apply, aε]
    rw [update_of_ne (a04_not_L123 m hm u)]
  have hz123_fix (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (ε : K) :
      lowerZ Q id (aε ε) m = lowerZ Q id a m := by
    rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL123_fix m hm ε]
  -- For `R ∈ K[V₁₂]`, `eval (upperProf Q (aε ε) r) R` (`r ∈ {1, 2}`) and `eval (aε ε ∘ lowerInitSub m) R` (`m ∈ {0, 4}`) are constant in `ε`:
  have hUr_fix (r : Fin 5) (hr : r = 1 ∨ r = 2) (R : MvPolynomial NonTop4 K)
      (h12 : w12Sub ∉ R.vars) (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    by_cases hw : Cube.weight u.1 ≤ 2
    · have hne12 : u ≠ w12Sub := fun h ↦ h12 (h ▸ hu)
      have hlt := upperInitMap_weight_lt4 r u hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aε]
      have hne04 : (⟨Fin.insertNth r true u.1, hlt⟩ : InitialVertex 4) ≠ a04V := by
        rw [← upperInitMap_val_of_le2 r u hw]
        rcases hr with rfl | rfl
        · intro heq; exact hne12 (upperInitMap_inj_on_le2 1 u w12Sub hw (by decide) (heq.trans case4B_lower_coords.2.2.2.2.2.2.2.2.1.symm))
        · exact edgeY5_2_13_props.2.2.2.2 u hw hne12
      rw [update_of_ne hne04]
    · have hw3 : Cube.weight u.1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
      rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3 with rfl | rfl | rfl | rfl
      · exact absurd hu h0
      · rcases hr with rfl | rfl
        · rw [show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hz123_fix 2 (Or.inr (Or.inl rfl)) ε
        · rw [show w3Sub 1 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hz123_fix 1 (Or.inl rfl) ε
      · rcases hr with rfl | rfl
        · rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hz123_fix 3 (Or.inr (Or.inr rfl)) ε
        · rw [show w3Sub 2 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide)]
          exact hz123_fix 3 (Or.inr (Or.inr rfl)) ε
      · exact absurd hu h3
  have hL04_fix (m : Fin 5) (hm : m = 0 ∨ m = 4) (R : MvPolynomial NonTop4 K)
      (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) (ε : K) :
      eval (aε ε ∘ lowerInitSub m) R = eval (a ∘ lowerInitSub m) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    dsimp only [Function.comp_apply, aε]
    have hne : lowerInitSub m u ≠ a04V := by
      rcases hm with rfl | rfl
      · intro heq; exact h3 ((lowerInitSub_injective 0 (heq.trans case4B_lower_coords.2.2.1.symm)) ▸ hu)
      · intro heq; exact h0 ((lowerInitSub_injective 4 (heq.trans case4B_lower_coords.2.2.2.2.2.2.1.symm)) ▸ hu)
    rw [update_of_ne hne]
  -- Exact linear expressions for `A(L_0'(aε ε))`, `B(L_0'(aε ε))`, `A(L_4'(aε ε))`, `B(L_4'(aε ε))`:
  let N0 : K := a a01V * a u5V * eval (a ∘ lowerInitSub 0) c.Bstar
  let D0_0 : K := a u5V * a a01V * eval (a ∘ lowerInitSub 0) c.At10
  let D0_1 : K := a u5V * eval (a ∘ lowerInitSub 0) c.At01 +
    a a01V * (eval (a ∘ lowerInitSub 0) c.A11 + a u5V * eval (a ∘ lowerInitSub 0) c.At11)
  let N4 : K := a a34V * a w12L4V * eval (a ∘ lowerInitSub 4) c.Bstar
  let D4_0 : K := a w12L4V * a a34V * eval (a ∘ lowerInitSub 4) c.At01
  let D4_1 : K := a w12L4V * eval (a ∘ lowerInitSub 4) c.At10 +
    a a34V * (eval (a ∘ lowerInitSub 4) c.A11 + a w12L4V * eval (a ∘ lowerInitSub 4) c.At11)
  have hN0_ne : N0 ≠ 0 := mul_ne_zero (mul_ne_zero ha01 hu5) hBstar_L0
  have hD0_ne : D0_0 ≠ 0 := mul_ne_zero (mul_ne_zero hu5 ha01) hAt10_L0
  have hN4_ne : N4 ≠ 0 := mul_ne_zero (mul_ne_zero ha34 hw12L4) hBstar_L4
  have hD4_ne : D4_0 ≠ 0 := mul_ne_zero (mul_ne_zero hw12L4 ha34) hAt01_L4
  have hBL0 (ε : K) : eval (aε ε ∘ lowerInitSub 0) (topBSub Q) = ε * N0 := by
    rw [d.hBeq, c.hBhat_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
      hL04_fix 0 (Or.inl rfl) c.Bstar c.hBstar_not.2.1 c.hBstar_not.2.2 ε]
    dsimp only [Function.comp_apply, aε, N0]
    rw [case4B_lower_coords.1, case4B_lower_coords.2.1, case4B_lower_coords.2.2.1,
      update_self, update_of_ne a01V_disjoint_4B.1, update_of_ne u5V_disjoint_4B.1]; ring
  have hAL0 (ε : K) : eval (aε ε ∘ lowerInitSub 0) (topASub Q) = D0_0 + ε * D0_1 := by
    rw [c.hA_nf, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_add, map_mul,
      eval_X, eval_X, eval_X,
      hL04_fix 0 (Or.inl rfl) c.At10 c.hAt10_not.2.1 c.hAt10_not.2.2 ε,
      hL04_fix 0 (Or.inl rfl) c.At01 c.hAt01_not.2.1 c.hAt01_not.2.2 ε,
      hL04_fix 0 (Or.inl rfl) c.A11 c.hA11_not.2.1 c.hA11_not.2.2 ε,
      hL04_fix 0 (Or.inl rfl) c.At11 c.hAt11_not.2.1 c.hAt11_not.2.2 ε]
    dsimp only [Function.comp_apply, aε, D0_0, D0_1]
    rw [case4B_lower_coords.1, case4B_lower_coords.2.1, case4B_lower_coords.2.2.1,
      update_self, update_of_ne a01V_disjoint_4B.1, update_of_ne u5V_disjoint_4B.1]; ring
  have hBL4 (ε : K) : eval (aε ε ∘ lowerInitSub 4) (topBSub Q) = ε * N4 := by
    rw [d.hBeq, c.hBhat_eq, map_mul, map_mul, map_mul, eval_X, eval_X, eval_X,
      hL04_fix 4 (Or.inr rfl) c.Bstar c.hBstar_not.2.1 c.hBstar_not.2.2 ε]
    dsimp only [Function.comp_apply, aε, N4]
    rw [show lowerInitSub 4 w12Sub = w12L4V from rfl, case4B_lower_coords.2.2.2.2.2.2.1,
      case4B_lower_coords.2.2.2.2.2.2.2.1, update_self,
      update_of_ne (by decide : a34V ≠ a04V), update_of_ne w12L4V_ne_a04V]; ring
  have hAL4 (ε : K) : eval (aε ε ∘ lowerInitSub 4) (topASub Q) = D4_0 + ε * D4_1 := by
    rw [c.hA_nf, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_add, map_mul,
      eval_X, eval_X, eval_X,
      hL04_fix 4 (Or.inr rfl) c.At10 c.hAt10_not.2.1 c.hAt10_not.2.2 ε,
      hL04_fix 4 (Or.inr rfl) c.At01 c.hAt01_not.2.1 c.hAt01_not.2.2 ε,
      hL04_fix 4 (Or.inr rfl) c.A11 c.hA11_not.2.1 c.hA11_not.2.2 ε,
      hL04_fix 4 (Or.inr rfl) c.At11 c.hAt11_not.2.1 c.hAt11_not.2.2 ε]
    dsimp only [Function.comp_apply, aε, D4_0, D4_1]
    rw [show lowerInitSub 4 w12Sub = w12L4V from rfl, case4B_lower_coords.2.2.2.2.2.2.1,
      case4B_lower_coords.2.2.2.2.2.2.2.1, update_self,
      update_of_ne (by decide : a34V ≠ a04V), update_of_ne w12L4V_ne_a04V]; ring
  -- Define univariate polynomials `pD0, pD4` and cleared `P_lim : Polynomial K`!
  let pD0 : Polynomial K := Polynomial.C D0_0 + Polynomial.C D0_1 * Polynomial.X
  let pD4 : Polynomial K := Polynomial.C D4_0 + Polynomial.C D4_1 * Polynomial.X
  let qAU (r : Fin 5) : Polynomial K :=
    Polynomial.C (-N0) * pD4 * Polynomial.C (MvPolynomial.eval (upperProf Q a r) c.At10) +
    Polynomial.C (-N4) * pD0 * Polynomial.C (MvPolynomial.eval (upperProf Q a r) c.At01) +
    Polynomial.C ((-N0) * (-N4)) * (Polynomial.C (MvPolynomial.eval (upperProf Q a r) c.A11) +
      Polynomial.X * Polynomial.C (MvPolynomial.eval (upperProf Q a r) c.At11))
  let P_lim : Polynomial K :=
    Polynomial.C (MvPolynomial.eval (upperProf Q a 1) c.Bstar) * qAU 2 -
    Polynomial.C (MvPolynomial.eval (upperProf Q a 2) c.Bstar) * qAU 1
  have hPlim_zero : P_lim = 0 := by
    have hpD0_ne : pD0 ≠ 0 := fun h0 ↦ hD0_ne (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pD0] using this)
    have hpD4_ne : pD4 ≠ 0 := fun h0 ↦ hD4_ne (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pD4] using this)
    by_contra hPne
    let bad : Finset K := {0} ∪ pD0.roots.toFinset ∪ pD4.roots.toFinset ∪ P_lim.roots.toFinset
    obtain ⟨ε, hε⟩ := Infinite.exists_notMem_finset bad
    have hε0 : ε ≠ 0 := fun h ↦ hε (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
    have hεD0 : D0_0 + ε * D0_1 ≠ 0 := fun h ↦ hε (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpD0_ne).mpr (by
        rw [Polynomial.IsRoot.def]; simp only [pD0, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h))))))
    have hεD4 : D4_0 + ε * D4_1 ≠ 0 := fun h ↦ hε (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpD4_ne).mpr (by
        rw [Polynomial.IsRoot.def]; simp only [pD4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h)))))
    have hA_all (m : Fin 5) : eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · rw [hAL0]; exact hεD0
      · rw [hL123_fix 1 (Or.inl rfl)]; exact hA1
      · rw [hL123_fix 2 (Or.inr (Or.inl rfl))]; exact hA2
      · rw [hL123_fix 3 (Or.inr (Or.inr rfl))]; exact hA3
      · rw [hAL4]; exact hεD4
    have hz0 : lowerZ Q id (aε ε) 0 = ε * (-N0) / (D0_0 + ε * D0_1) := by
      rw [lowerZ_id_eq hMA, hBL0, hAL0]; ring
    have hz4 : lowerZ Q id (aε ε) 4 = ε * (-N4) / (D4_0 + ε * D4_1) := by
      rw [lowerZ_id_eq hMA, hBL4, hAL4]; ring
    have hz0_ne : lowerZ Q id (aε ε) 0 ≠ 0 := by rw [hz0]; exact div_ne_zero (mul_ne_zero hε0 (neg_ne_zero.mpr hN0_ne)) hεD0
    have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by rw [hz4]; exact div_ne_zero (mul_ne_zero hε0 (neg_ne_zero.mpr hN4_ne)) hεD4
    have hcr := cross_U1_U2_4_2 d (aε ε) hA_all hz0_ne hz4_ne
    have hBU_eval (r : Fin 5) (hr : r = 1 ∨ r = 2) :
        eval (upperProf Q (aε ε) r) d.Bhat = ε * eval (upperProf Q a r) c.Bstar := by
      rw [c.hBhat_eq, map_mul, eval_X, hUr_fix r hr c.Bstar c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2 ε]
      have hlt := upperInitMap_weight_lt4 r w12Sub (by decide)
      rw [upperProf_of_lt _ _ _ _ hlt]
      have h04 : (⟨Fin.insertNth r true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V := by
        rcases hr with rfl | rfl <;> (apply Subtype.ext; dsimp only; decide)
      rw [h04]; dsimp only [aε]; rw [update_self]
    have hAU_eval (r : Fin 5) (hr : r = 1 ∨ r = 2) :
        eval (upperProf Q (aε ε) r) (topASub Q) =
          ε ^ 2 * (qAU r).eval ε / ((D0_0 + ε * D0_1) * (D4_0 + ε * D4_1)) := by
      rw [c.hA_nf, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_add, map_mul,
        eval_X, eval_X, eval_X,
        hUr_fix r hr c.At10 c.hAt10_not.1 c.hAt10_not.2.1 c.hAt10_not.2.2 ε,
        hUr_fix r hr c.At01 c.hAt01_not.1 c.hAt01_not.2.1 c.hAt01_not.2.2 ε,
        hUr_fix r hr c.A11 c.hA11_not.1 c.hA11_not.2.1 c.hA11_not.2.2 ε,
        hUr_fix r hr c.At11 c.hAt11_not.1 c.hAt11_not.2.1 c.hAt11_not.2.2 ε]
      have hlt := upperInitMap_weight_lt4 r w12Sub (by decide)
      have hw12 : upperProf Q (aε ε) r w12Sub = ε := by
        rw [upperProf_of_lt _ _ _ _ hlt,
          show (⟨Fin.insertNth r true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V by
            rcases hr with rfl | rfl <;> (apply Subtype.ext; dsimp only; decide)]
        dsimp only [aε]; rw [update_self]
      have hy0 : upperProf Q (aε ε) r (w3Sub 0) = lowerZ Q id (aε ε) 0 := by
        rw [show w3Sub 0 = upSlot r 0 by rcases hr with rfl | rfl <;> decide]
        exact upperProf_upSlot Q (aε ε) (by rcases hr with rfl | rfl <;> decide)
      have hy3 : upperProf Q (aε ε) r (w3Sub 3) = lowerZ Q id (aε ε) 4 := by
        rw [show w3Sub 3 = upSlot r 4 by rcases hr with rfl | rfl <;> decide]
        exact upperProf_upSlot Q (aε ε) (by rcases hr with rfl | rfl <;> decide)
      rw [hw12, hy0, hy3, hz0, hz4]
      dsimp only [qAU, pD0, pD4]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      field_simp [hεD0, hεD4]
    rw [hBU_eval 1 (Or.inl rfl), hBU_eval 2 (Or.inr rfl),
      hAU_eval 1 (Or.inl rfl), hAU_eval 2 (Or.inr rfl)] at hcr
    have hP0 : P_lim.eval ε = 0 := by
      dsimp only [P_lim]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := congrArg (· * ((D0_0 + ε * D0_1) * (D4_0 + ε * D4_1))) hcr
      field_simp [hεD0, hεD4] at h1
      exact sub_eq_zero.mpr h1
    exact hε (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hP0)))
  -- Evaluate `P_lim = 0` at `ε = 0`!
  have hlim0 := congrArg (Polynomial.eval 0) hPlim_zero
  dsimp only [P_lim, qAU, pD0, pD4] at hlim0
  simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero] at hlim0
  -- Substitute `(4B-rat)` on `U₁', U₂', L₀', L₄'` and exact 5-cube tuple coincidences!
  have hAt10_U (r : Fin 5) := congrArg (MvPolynomial.eval (upperProf Q a r)) c.hAt10_rat
  have hAt01_U (r : Fin 5) := congrArg (MvPolynomial.eval (upperProf Q a r)) c.hAt01_rat
  have hA11_U (r : Fin 5) := congrArg (MvPolynomial.eval (upperProf Q a r)) c.hA11_rat
  have hAt10_0 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 0)) c.hAt10_rat
  have hAt01_4 := congrArg (MvPolynomial.eval (a ∘ lowerInitSub 4)) c.hAt01_rat
  simp only [map_mul, eval_C, eval_rename] at hAt10_U hAt01_U hA11_U hAt10_0 hAt01_4
  -- Show `upperProf Q a 1 ∘ tupleBot = a ∘ lowerInitSub 0 ∘ tuple0` and `upperProf Q a 1 ∘ tuple3 = a ∘ lowerInitSub 0 ∘ tupleM`!
  have hcoinc1 : upperProf Q a 1 ∘ tupleBot = a ∘ lowerInitSub 0 ∘ tuple0 := by
    funext i; dsimp only [Function.comp_apply]
    have hlt := upperInitMap_weight_lt4 1 (tupleBot i) (tupleBot_le2 i)
    rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 (tupleBot i) (tupleBot_le2 i),
      lower0_tuple0_eq_upper1_tupleBot i]
  have hcoinc2 : upperProf Q a 1 ∘ tuple3 = a ∘ lowerInitSub 0 ∘ tupleM := by
    funext i; dsimp only [Function.comp_apply]
    have hlt := upperInitMap_weight_lt4 1 (tuple3 i) (tuple3_le2 i)
    rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 1 (tuple3 i) (tuple3_le2 i),
      lower0_tupleM_eq_upper1_tuple3 i]
  -- Extract ratios cleanly:
  dsimp only
  have hR_At10 (r : Fin 5) (hB : eval (upperProf Q a r) c.Bstar ≠ 0)
      (hp0 : eval (upperProf Q a r ∘ tuple0) c.p ≠ 0) (hqM : eval (upperProf Q a r ∘ tupleM) c.q ≠ 0) :
      eval (upperProf Q a r) c.At10 / eval (upperProf Q a r) c.Bstar =
        (eval (upperProf Q a r ∘ tuple0) c.q * eval (upperProf Q a r ∘ tupleM) c.p) /
          (c.k * eval (upperProf Q a r ∘ tuple0) c.p * eval (upperProf Q a r ∘ tupleM) c.q) := by
    field_simp [hB, c.hk_ne, hp0, hqM]; linear_combination hAt10_U r
  have hR_At01 (r : Fin 5) (hB : eval (upperProf Q a r) c.Bstar ≠ 0)
      (hp3 : eval (upperProf Q a r ∘ tuple3) c.p ≠ 0) (hqM : eval (upperProf Q a r ∘ tupleM) c.q ≠ 0) :
      eval (upperProf Q a r) c.At01 / eval (upperProf Q a r) c.Bstar =
        (eval (upperProf Q a r ∘ tuple3) c.q * eval (upperProf Q a r ∘ tupleM) c.p) /
          (c.k' * eval (upperProf Q a r ∘ tuple3) c.p * eval (upperProf Q a r ∘ tupleM) c.q) := by
    field_simp [hB, c.hk'_ne, hp3, hqM]; linear_combination hAt01_U r
  have hR_A11 (r : Fin 5) (hB : eval (upperProf Q a r) c.Bstar ≠ 0)
      (hpB : eval (upperProf Q a r ∘ tupleBot) c.p ≠ 0) (hqM : eval (upperProf Q a r ∘ tupleM) c.q ≠ 0) :
      eval (upperProf Q a r) c.A11 / eval (upperProf Q a r) c.Bstar =
        (eval (upperProf Q a r ∘ tupleBot) c.q * eval (upperProf Q a r ∘ tupleM) c.p) /
          (c.k * c.k' * eval (upperProf Q a r ∘ tupleBot) c.p * eval (upperProf Q a r ∘ tupleM) c.q) := by
    field_simp [hB, c.hk_ne, c.hk'_ne, hpB, hqM]; linear_combination hA11_U r
  have hdz0 : (-N0) / D0_0 =
      -c.k * (eval (a ∘ lowerInitSub 0 ∘ tuple0) c.p * eval (a ∘ lowerInitSub 0 ∘ tupleM) c.q) /
        (eval (a ∘ lowerInitSub 0 ∘ tuple0) c.q * eval (a ∘ lowerInitSub 0 ∘ tupleM) c.p) := by
    dsimp only [N0, D0_0]
    field_simp [ha01, hu5, hAt10_L0, hqL0_0, hpL0_M]
    rw [Function.comp_assoc, Function.comp_assoc] at hAt10_0
    linear_combination hAt10_0
  have hdz4 : (-N4) / D4_0 =
      -c.k' * (eval (a ∘ lowerInitSub 4 ∘ tuple3) c.p * eval (a ∘ lowerInitSub 4 ∘ tupleM) c.q) /
        (eval (a ∘ lowerInitSub 4 ∘ tuple3) c.q * eval (a ∘ lowerInitSub 4 ∘ tupleM) c.p) := by
    dsimp only [N4, D4_0]
    field_simp [ha34, hw12L4, hAt01_L4, hqL4_3, hpL4_M]
    rw [Function.comp_assoc, Function.comp_assoc] at hAt01_4
    linear_combination hAt01_4
  -- Divide `hlim0` by `Bstar(U₁') * Bstar(U₂') * D0_0 * D4_0`!
  have hE_eq :
      ((-N0) / D0_0) * (eval (upperProf Q a 1) c.At10 / eval (upperProf Q a 1) c.Bstar) +
      ((-N4) / D4_0) * (eval (upperProf Q a 1) c.At01 / eval (upperProf Q a 1) c.Bstar) +
      ((-N0) / D0_0) * ((-N4) / D4_0) * (eval (upperProf Q a 1) c.A11 / eval (upperProf Q a 1) c.Bstar) =
      ((-N0) / D0_0) * (eval (upperProf Q a 2) c.At10 / eval (upperProf Q a 2) c.Bstar) +
      ((-N4) / D4_0) * (eval (upperProf Q a 2) c.At01 / eval (upperProf Q a 2) c.Bstar) +
      ((-N0) / D0_0) * ((-N4) / D4_0) * (eval (upperProf Q a 2) c.A11 / eval (upperProf Q a 2) c.Bstar) := by
    field_simp [hBU1, hBU2, hD0_ne, hD4_ne]
    linear_combination -hlim0
  rw [hR_At10 1 hBU1 hpU1_0 hqU1_M, hR_At01 1 hBU1 hpU1_3 hqU1_M, hR_A11 1 hBU1 hpU1_B hqU1_M,
    hR_At10 2 hBU2 hpU2_0 hqU2_M, hR_At01 2 hBU2 hpU2_3 hqU2_M, hR_A11 2 hBU2 hpU2_B hqU2_M,
    hdz0, hdz4] at hE_eq
  rw [← hcoinc1, ← hcoinc2] at hE_eq
  -- Cancel `dotZ4` on LHS and match exact goal!
  have hcoinc1' : eval (a ∘ lowerInitSub 0 ∘ tuple0) c.p = eval (upperProf Q a 1 ∘ tupleBot) c.p := by rw [hcoinc1]
  have hcoinc1q : eval (a ∘ lowerInitSub 0 ∘ tuple0) c.q = eval (upperProf Q a 1 ∘ tupleBot) c.q := by rw [hcoinc1]
  have hcoinc2' : eval (a ∘ lowerInitSub 0 ∘ tupleM) c.p = eval (upperProf Q a 1 ∘ tuple3) c.p := by rw [hcoinc2]
  have hcoinc2q : eval (a ∘ lowerInitSub 0 ∘ tupleM) c.q = eval (upperProf Q a 1 ∘ tuple3) c.q := by rw [hcoinc2]
  rw [hcoinc1', hcoinc1q, hcoinc2', hcoinc2q]
  have hpU1_0' := hpU1_0; have hpU1_3' := hpU1_3; have hpU1_B' := hpU1_B
  have hqU1_M' := hqU1_M; have hqU1_B' := hqU1_B
  have hpU2_0' := hpU2_0; have hpU2_3' := hpU2_3; have hpU2_B' := hpU2_B
  have hqU2_M' := hqU2_M; have hpL4_M' := hpL4_M; have hqL4_3' := hqL4_3
  have hk := c.hk_ne; have hk' := c.hk'_ne
  -- Note `q(U₁'(tuple0))` etc. might be 0? Wait: in `fval`, `a / 0 = 0` wouldn't happen if `q ≠ 0` — wait:
  -- on LHS `fval (uP 1 tuple0) = p/q` is in the DENOMINATOR, so `q(U₁'(tuple0))` moves to the NUMERATOR!
  -- Wait: if `q(U₁'(tuple0)) = 0`, then `fval (uP 1 tuple0) = p / 0 = 0`, so `1 / fval = 0`, which is STILL `q / p = 0 / p = 0`!!
  -- Check Lean's `div_div_eq_mul_div`: `a / (p / q) = a * q / p` holds EVEN WHEN `q = 0` (`a / 0 = 0 = a * 0 / p`)!!
  have hdiv_inv (x y z : K) : x / (y / z) = x * z / y := by
    by_cases hz : z = 0
    · subst hz; simp
    · field_simp [hz]
  have hdiv_prod (a1 a2 b1 b2 c1 c2 d1 d2 : K) :
      -(a1 / a2 * (b1 / b2)) / (c1 / c2 * (d1 / d2)) = -(a1 * b1 * c2 * d2) / (a2 * b2 * c1 * d1) := by
    by_cases hc2 : c2 = 0
    · subst hc2; simp
    · by_cases hd2 : d2 = 0
      · subst hd2; simp
      · field_simp [hc2, hd2]
  rw [hdiv_prod, hdiv_inv, hdiv_inv, hdiv_inv, hdiv_inv, hdiv_inv]
  field_simp [hk, hk', hpU1_0', hpU1_3', hpU1_B', hqU1_M', hqU1_B',
    hpU2_0', hpU2_3', hpU2_B', hqU2_M', hpL4_M', hqL4_3'] at hE_eq ⊢
  linear_combination hE_eq

/-- Build a single nonzero `a04V`-free polynomial guard `G_all` whose nonvanishing at `a` (with `a a04V = 0`)
implies ALL hypotheses of `case4B_Einv_eq c a ha04`! -/
private theorem exists_case4B_Einv_guard [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ a04V ∉ G.vars ∧
      ∀ a : InitialData 4 K, a a04V = 0 → eval a G ≠ 0 →
        let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q;
        let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t;
        let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t;
        -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3)) =
          fval (uP 2 tupleM) / fval (uP 2 tuple0) * (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) +
          fval (uP 2 tupleM) / fval (uP 2 tuple3) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) +
          fval (uP 2 tupleM) / fval (uP 2 tupleBot) *
            (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) := by
  letI : DecidableEq K := Classical.decEq K
  let d : TopB0Data Q := c.toTopB0Data
  have hMA := d.hyp.cand.multiAffine
  -- Helper: `evalZeroVar a04V (numU01 1 F) ≠ 0` for any nonzero multiaffine `F ∈ K[V₁₂]`!
  have hU1_ne (F : MvPolynomial NonTop4 K) (hFne : F ≠ 0) (hFdeg : ∀ u, F.degreeOf u ≤ 1)
      (h12 : w12Sub ∉ F.vars) (h0 : w3Sub 0 ∉ F.vars) (h3 : w3Sub 3 ∉ F.vars) :
      evalZeroVar a04V (numU01 (Q := Q) 1 F) ≠ 0 := by
    obtain ⟨a, ha0, ha⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) hFne hFdeg h12 h0 h3
      (S₀ := {a04V}) (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
    intro h0'; apply ha
    have h1 := congrArg (MvPolynomial.eval a) h0'
    rw [map_zero, eval_evalZeroVar,
      show update a a04V 0 = a by rw [← ha0 a04V (Finset.mem_singleton_self _), update_eq_self]] at h1
    exact h1
  -- Helper: `rename t R` properties for `t ∈ {tupleBot, tuple3, tuple0, tupleM}` and `R ∈ {c.p, c.q}`!
  have hren_props (b : Fin 4) (R : MvPolynomial (Fin 3) K) (hRne : R ≠ 0) (hRdeg : ∀ i, R.degreeOf i ≤ 1) :
      rename (v12Tuple b) R ≠ 0 ∧ (∀ u, (rename (v12Tuple b) R).degreeOf u ≤ 1) ∧
        w12Sub ∉ (rename (v12Tuple b) R).vars ∧ w3Sub 0 ∉ (rename (v12Tuple b) R).vars ∧
        w3Sub 3 ∉ (rename (v12Tuple b) R).vars := by
    have hinj : Injective (v12Tuple b) := fun i j h ↦ by
      have := v12Tuple_injective (a₁ := (b, i)) (a₂ := (b, j)) h; exact congrArg Prod.snd this
    refine ⟨fun h0 ↦ hRne (rename_injective _ hinj (h0.trans (map_zero _).symm)),
      fun u ↦ by
        by_cases hu : ∃ i : Fin 3, v12Tuple b i = u
        · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective hinj]; exact hRdeg i
        · have hnot : u ∉ (rename (v12Tuple b) R).vars := fun hm ↦ by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩
          rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1,
      ?_, ?_, ?_⟩ <;>
    · intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
      first
      | exact (v12Tuple_ne_excluded b i).1 hi
      | exact (v12Tuple_ne_excluded b i).2.1 hi
      | exact (v12Tuple_ne_excluded b i).2.2 hi
  have hL04_not_a04 (m : Fin 5) (hm : m = 0 ∨ m = 4) (R : MvPolynomial NonTop4 K)
      (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
      a04V ∉ (rename (lowerInitSub m) R).vars := fun h ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
    rcases hm with rfl | rfl
    · exact h3 ((lowerInitSub_injective 0 (heq.trans case4B_lower_coords.2.2.1.symm)) ▸ hu)
    · exact h0 ((lowerInitSub_injective 4 (heq.trans case4B_lower_coords.2.2.2.2.2.2.1.symm)) ▸ hu)
  have hL123_not_a04 (m : Fin 5) (hm : m = 1 ∨ m = 2 ∨ m = 3) (R : MvPolynomial NonTop4 K) :
      a04V ∉ (rename (lowerInitSub m) R).vars := fun h ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
    exact a04_not_L123 m hm u heq
  -- Pack all factors as a list of nonzero `a04V`-free polynomials and take their product!
  let facs : List (MvPolynomial (InitialVertex 4) K) := [
    X a01V, X u5V, X a34V, X w12L4V,
    rename (lowerInitSub 0) c.At10,
    rename (lowerInitSub 4) c.At01,
    rename (lowerInitSub 0) c.Bstar,
    rename (lowerInitSub 4) c.Bstar,
    rename (lowerInitSub 1) (topASub Q),
    rename (lowerInitSub 2) (topASub Q),
    rename (lowerInitSub 3) (topASub Q),
    evalZeroVar a04V (numU01 (Q := Q) 1 c.Bstar),
    numU2_V12 (Q := Q) c.Bstar,
    evalZeroVar a04V (numU01 (Q := Q) 1 (rename tuple0 c.p)),
    evalZeroVar a04V (numU01 (Q := Q) 1 (rename tuple3 c.p)),
    evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleBot c.p)),
    evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleM c.q)),
    evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleBot c.q)),
    numU2_V12 (Q := Q) (rename tuple0 c.p),
    numU2_V12 (Q := Q) (rename tuple3 c.p),
    numU2_V12 (Q := Q) (rename tupleBot c.p),
    numU2_V12 (Q := Q) (rename tupleM c.q),
    rename (lowerInitSub 0) (rename tupleM c.p),
    rename (lowerInitSub 0) (rename tuple0 c.q),
    rename (lowerInitSub 4) (rename tupleM c.p),
    rename (lowerInitSub 4) (rename tuple3 c.q)]
  have hfac_ne : ∀ P ∈ facs, P ≠ 0 := by
    intro P hP
    have hp0 := hren_props 2 c.p c.hp_ne c.hp_deg
    have hp3 := hren_props 1 c.p c.hp_ne c.hp_deg
    have hpB := hren_props 0 c.p c.hp_ne c.hp_deg
    have hpM := hren_props 3 c.p c.hp_ne c.hp_deg
    have hq0 := hren_props 2 c.q c.hq_ne c.hq_deg
    have hq3 := hren_props 1 c.q c.hq_ne c.hq_deg
    have hqB := hren_props 0 c.q c.hq_ne c.hq_deg
    have hqM := hren_props 3 c.q c.hq_ne c.hq_deg
    simp only [facs, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact X_ne_zero _
    · exact X_ne_zero _
    · exact X_ne_zero _
    · exact X_ne_zero _
    · exact fun h0 ↦ c.hAt10_ne (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ c.hAt01_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ c.hBstar_ne (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ c.hBstar_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
    · exact hU1_ne c.Bstar c.hBstar_ne c.hBstar_deg c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2
    · exact numU2_V12_ne_zero d c.hBstar_ne c.hBstar_deg c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2
    · exact hU1_ne _ hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.1 hp0.2.2.2.2
    · exact hU1_ne _ hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 hp3.2.2.2.2
    · exact hU1_ne _ hpB.1 hpB.2.1 hpB.2.2.1 hpB.2.2.2.1 hpB.2.2.2.2
    · exact hU1_ne _ hqM.1 hqM.2.1 hqM.2.2.1 hqM.2.2.2.1 hqM.2.2.2.2
    · exact hU1_ne _ hqB.1 hqB.2.1 hqB.2.2.1 hqB.2.2.2.1 hqB.2.2.2.2
    · exact numU2_V12_ne_zero d hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.1 hp0.2.2.2.2
    · exact numU2_V12_ne_zero d hp3.1 hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 hp3.2.2.2.2
    · exact numU2_V12_ne_zero d hpB.1 hpB.2.1 hpB.2.2.1 hpB.2.2.2.1 hpB.2.2.2.2
    · exact numU2_V12_ne_zero d hqM.1 hqM.2.1 hqM.2.2.1 hqM.2.2.2.1 hqM.2.2.2.2
    · exact fun h0 ↦ hpM.1 (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ hq0.1 (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ hpM.1 (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
    · exact fun h0 ↦ hq3.1 (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
  have hfac_not : ∀ P ∈ facs, a04V ∉ P.vars := by
    intro P hP
    have hp0 := hren_props 2 c.p c.hp_ne c.hp_deg
    have hp3 := hren_props 1 c.p c.hp_ne c.hp_deg
    have hpB := hren_props 0 c.p c.hp_ne c.hp_deg
    have hpM := hren_props 3 c.p c.hp_ne c.hp_deg
    have hq0 := hren_props 2 c.q c.hq_ne c.hq_deg
    have hq3 := hren_props 1 c.q c.hq_ne c.hq_deg
    have hqM := hren_props 3 c.q c.hq_ne c.hq_deg
    simp only [facs, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [MvPolynomial.vars_X, Finset.mem_singleton]; exact a01V_disjoint_4B.1.symm
    · rw [MvPolynomial.vars_X, Finset.mem_singleton]; exact u5V_disjoint_4B.1.symm
    · rw [MvPolynomial.vars_X, Finset.mem_singleton]; decide
    · rw [MvPolynomial.vars_X, Finset.mem_singleton]; exact w12L4V_ne_a04V.symm
    · exact hL04_not_a04 0 (Or.inl rfl) c.At10 c.hAt10_not.2.1 c.hAt10_not.2.2
    · exact hL04_not_a04 4 (Or.inr rfl) c.At01 c.hAt01_not.2.1 c.hAt01_not.2.2
    · exact hL04_not_a04 0 (Or.inl rfl) c.Bstar c.hBstar_not.2.1 c.hBstar_not.2.2
    · exact hL04_not_a04 4 (Or.inr rfl) c.Bstar c.hBstar_not.2.1 c.hBstar_not.2.2
    · exact hL123_not_a04 1 (Or.inl rfl) _
    · exact hL123_not_a04 2 (Or.inr (Or.inl rfl)) _
    · exact hL123_not_a04 3 (Or.inr (Or.inr rfl)) _
    · exact notMem_vars_evalZeroVar a04V _
    · exact notMem_a04V_numU2_V12 d c.hBstar_deg c.hBstar_not.1 c.hBstar_not.2.1 c.hBstar_not.2.2
    · exact notMem_vars_evalZeroVar a04V _
    · exact notMem_vars_evalZeroVar a04V _
    · exact notMem_vars_evalZeroVar a04V _
    · exact notMem_vars_evalZeroVar a04V _
    · exact notMem_vars_evalZeroVar a04V _
    · exact notMem_a04V_numU2_V12 d hp0.2.1 hp0.2.2.1 hp0.2.2.2.1 hp0.2.2.2.2
    · exact notMem_a04V_numU2_V12 d hp3.2.1 hp3.2.2.1 hp3.2.2.2.1 hp3.2.2.2.2
    · exact notMem_a04V_numU2_V12 d hpB.2.1 hpB.2.2.1 hpB.2.2.2.1 hpB.2.2.2.2
    · exact notMem_a04V_numU2_V12 d hqM.2.1 hqM.2.2.1 hqM.2.2.2.1 hqM.2.2.2.2
    · exact hL04_not_a04 0 (Or.inl rfl) _ hpM.2.2.2.1 hpM.2.2.2.2
    · exact hL04_not_a04 0 (Or.inl rfl) _ hq0.2.2.2.1 hq0.2.2.2.2
    · exact hL04_not_a04 4 (Or.inr rfl) _ hpM.2.2.2.1 hpM.2.2.2.2
    · exact hL04_not_a04 4 (Or.inr rfl) _ hq3.2.2.2.1 hq3.2.2.2.2
  refine ⟨facs.prod, List.prod_ne_zero (fun h0 ↦ hfac_ne 0 h0 rfl), ?_, fun a ha04 haG ↦ ?_⟩
  · have hprod_not : ∀ l : List (MvPolynomial (InitialVertex 4) K),
        (∀ P ∈ l, a04V ∉ P.vars) → a04V ∉ l.prod.vars := by
      intro l hl; induction l with
      | nil => simp
      | cons P t ih =>
        rw [List.prod_cons]
        exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
          (hl P (List.mem_cons_self ..)) (ih fun Q hQ ↦ hl Q (List.mem_cons_of_mem P hQ))
    exact hprod_not facs hfac_not
  · have hev_all : ∀ P ∈ facs, eval a P ≠ 0 := fun P hP h0 ↦ haG (by
      rw [map_list_prod]; exact List.prod_eq_zero (List.mem_map.mpr ⟨P, hP, h0⟩))
    have hget (P : MvPolynomial (InitialVertex 4) K) (hP : P ∈ facs) : eval a P ≠ 0 := hev_all P hP
    have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    have ha01 : a a01V ≠ 0 := by simpa using hget (X a01V) (by simp [facs])
    have hu5 : a u5V ≠ 0 := by simpa using hget (X u5V) (by simp [facs])
    have ha34 : a a34V ≠ 0 := by simpa using hget (X a34V) (by simp [facs])
    have hw12L4 : a w12L4V ≠ 0 := by simpa using hget (X w12L4V) (by simp [facs])
    have hAt10_L0 : eval (a ∘ lowerInitSub 0) c.At10 ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 0) c.At10) (by simp [facs])
    have hAt01_L4 : eval (a ∘ lowerInitSub 4) c.At01 ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 4) c.At01) (by simp [facs])
    have hBstar_L0 : eval (a ∘ lowerInitSub 0) c.Bstar ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 0) c.Bstar) (by simp [facs])
    have hBstar_L4 : eval (a ∘ lowerInitSub 4) c.Bstar ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 4) c.Bstar) (by simp [facs])
    have hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 1) (topASub Q)) (by simp [facs])
    have hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 2) (topASub Q)) (by simp [facs])
    have hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
      simpa [eval_rename] using hget (rename (lowerInitSub 3) (topASub Q)) (by simp [facs])
    have hU1_ext (F : MvPolynomial NonTop4 K) (hFdeg : ∀ u, F.degreeOf u ≤ 1)
        (h0 : w3Sub 0 ∉ F.vars) (h3 : w3Sub 3 ∉ F.vars)
        (hmem : evalZeroVar a04V (numU01 (Q := Q) 1 F) ∈ facs) :
        eval (upperProf Q a 1) F ≠ 0 := by
      have h1 := hget _ hmem
      rw [eval_evalZeroVar, hupd04, eval_numU01 d (Or.inr rfl) hFdeg h0 h3 a hA2 hA3] at h1
      exact right_ne_zero_of_mul h1
    have hU2_ext (F : MvPolynomial NonTop4 K) (hFdeg : ∀ u, F.degreeOf u ≤ 1)
        (h0 : w3Sub 0 ∉ F.vars) (h3 : w3Sub 3 ∉ F.vars)
        (hmem : numU2_V12 (Q := Q) F ∈ facs) :
        eval (upperProf Q a 2) F ≠ 0 := by
      have h1 := hget _ hmem
      rw [eval_numU2_V12 d hFdeg h0 h3 a hA1 hA3] at h1
      exact right_ne_zero_of_mul h1
    have hp0 := hren_props 2 c.p c.hp_ne c.hp_deg
    have hp3 := hren_props 1 c.p c.hp_ne c.hp_deg
    have hpB := hren_props 0 c.p c.hp_ne c.hp_deg
    have hqB := hren_props 0 c.q c.hq_ne c.hq_deg
    have hqM := hren_props 3 c.q c.hq_ne c.hq_deg
    refine case4B_Einv_eq c a ha04 ha01 hu5 ha34 hw12L4 hAt10_L0 hAt01_L4 hBstar_L0 hBstar_L4
      hA1 hA2 hA3
      (hU1_ext c.Bstar c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 (by simp [facs]))
      (hU2_ext c.Bstar c.hBstar_deg c.hBstar_not.2.1 c.hBstar_not.2.2 (by simp [facs]))
      (by simpa [eval_rename, tuple0_eq_v12_fun] using hU1_ext _ hp0.2.1 hp0.2.2.2.1 hp0.2.2.2.2 (by simp [facs, tuple0_eq_v12_fun]))
      (by simpa [eval_rename, tuple3_eq_v12_fun] using hU1_ext _ hp3.2.1 hp3.2.2.2.1 hp3.2.2.2.2 (by simp [facs, tuple3_eq_v12_fun]))
      (by simpa [eval_rename, tupleBot_eq_v12_fun] using hU1_ext _ hpB.2.1 hpB.2.2.2.1 hpB.2.2.2.2 (by simp [facs, tupleBot_eq_v12_fun]))
      (by simpa [eval_rename, tupleM_eq_v12_fun] using hU1_ext _ hqM.2.1 hqM.2.2.2.1 hqM.2.2.2.2 (by simp [facs, tupleM_eq_v12_fun]))
      (by simpa [eval_rename, tupleBot_eq_v12_fun] using hU1_ext _ hqB.2.1 hqB.2.2.2.1 hqB.2.2.2.2 (by simp [facs, tupleBot_eq_v12_fun]))
      (by simpa [eval_rename, tuple0_eq_v12_fun] using hU2_ext _ hp0.2.1 hp0.2.2.2.1 hp0.2.2.2.2 (by simp [facs, tuple0_eq_v12_fun]))
      (by simpa [eval_rename, tuple3_eq_v12_fun] using hU2_ext _ hp3.2.1 hp3.2.2.2.1 hp3.2.2.2.2 (by simp [facs, tuple3_eq_v12_fun]))
      (by simpa [eval_rename, tupleBot_eq_v12_fun] using hU2_ext _ hpB.2.1 hpB.2.2.2.1 hpB.2.2.2.2 (by simp [facs, tupleBot_eq_v12_fun]))
      (by simpa [eval_rename, tupleM_eq_v12_fun] using hU2_ext _ hqM.2.1 hqM.2.2.2.1 hqM.2.2.2.2 (by simp [facs, tupleM_eq_v12_fun]))
      (by simpa [eval_rename, Function.comp_assoc] using hget (rename (lowerInitSub 0) (rename tupleM c.p)) (by simp [facs]))
      (by simpa [eval_rename, Function.comp_assoc] using hget (rename (lowerInitSub 0) (rename tuple0 c.q)) (by simp [facs]))
      (by simpa [eval_rename, Function.comp_assoc] using hget (rename (lowerInitSub 4) (rename tupleM c.p)) (by simp [facs]))
      (by simpa [eval_rename, Function.comp_assoc] using hget (rename (lowerInitSub 4) (rename tuple3 c.q)) (by simp [facs]))

/-- Helper: `eval (upperProf Q a 2) (rename tupleM R)` for `R : MvPolynomial (Fin 3) K` with `2 ∉ R.vars`
depends only on `S₈` (specifically `w03` and `y₂ = z₃`), and its `numU2_S8` is nonzero if `R ≠ 0`. -/
private theorem numU2_S8_tupleM_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {R : MvPolynomial (Fin 3) K} (hRne : R ≠ 0)
    (hRdeg : ∀ i : Fin 3, R.degreeOf i ≤ 1) (hR2 : (2 : Fin 3) ∉ R.vars) :
    numU2_S8 (Q := Q) (rename tupleM R) ≠ 0 ∧
      a04V ∉ (numU2_S8 (Q := Q) (rename tupleM R)).vars ∧
      a01V ∉ (numU2_S8 (Q := Q) (rename tupleM R)).vars ∧
      u5V ∉ (numU2_S8 (Q := Q) (rename tupleM R)).vars ∧
      v01011 ∉ (numU2_S8 (Q := Q) (rename tupleM R)).vars := by
  have hMA := d.hyp.cand.multiAffine
  have hle2_or_y2 : ∀ u ∈ (rename tupleM R).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hu)
    fin_cases i
    · left; exact tupleM_0_le2
    · right; decide
    · exact absurd hi hR2
  have hdeg : ∀ u : NonTop4, (rename tupleM R).degreeOf u ≤ 1 := fun u ↦ by
    by_cases hu : ∃ i : Fin 3, tupleM i = u
    · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective tupleM_injective]; exact hRdeg i
    · have hnot : u ∉ (rename tupleM R).vars := fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩
      rw [notMem_vars_iff_degreeOf_eq_zero.mp hnot]; exact Nat.zero_le 1
  have hren_ne : rename tupleM R ≠ 0 := fun h0 ↦
    hRne (rename_injective _ tupleM_injective (h0.trans (map_zero _).symm))
  have hnum_ne : numU2_S8 (Q := Q) (rename tupleM R) ≠ 0 := by
    intro h0; apply hren_ne
    have hA3_ne : rename (lowerInitSub 3) (topASub Q) ≠ 0 := fun h ↦
      (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h.trans (map_zero _).symm))
    refine eq_zero_of_eval_upperProf_zero_S8_U2 d hle2_or_y2 hA3_ne fun a ha ↦ ?_
    rw [eval_rename] at ha
    have hev := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, eval_numU2_S8 d hdeg hle2_or_y2 a ha] at hev
    exact (mul_eq_zero.mp hev).resolve_left ha
  have hnot_v (w : InitialVertex 4)
      (hL3 : ∀ u : NonTop4, lowerInitSub 3 u ≠ w)
      (hU2 : upperInitMap 2 (tupleM 0) ≠ w) :
      w ∉ (numU2_S8 (Q := Q) (rename tupleM R)).vars := by
    dsimp only [numU2_S8]
    rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA]
    have hL (P : MvPolynomial NonTop4 K) : w ∉ (rename (lowerInitSub 3) P).vars := fun h ↦ by
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h); exact hL3 u hu
    have hU (P : MvPolynomial NonTop4 K) (hsub : P.vars ⊆ (rename tupleM R).vars) (hnot2 : w3Sub 2 ∉ P.vars) :
        w ∉ (rename (upperInitMap 2) P).vars := fun h ↦ by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ (hsub hu))
      fin_cases i
      · exact hU2 heq
      · exact hnot2 (show w3Sub 2 = tupleM 1 by decide ▸ hu)
      · exact hR2 hi
    intro hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim (hL _)
        (hU _ (vars_evalZeroVar_subset _ _) (notMem_vars_evalZeroVar _ _))
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim (hL _)
        (hU _ (vars_pderiv_sub _ _) (notMem_vars_pderiv_of_degreeOf_le_one (hdeg (w3Sub 2))))
  exact ⟨hnum_ne,
    hnot_v a04V (fun u ↦ a04_not_L123 3 (Or.inr (Or.inr rfl)) u) (by decide),
    hnot_v a01V (fun u ↦ (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.1) (by decide),
    hnot_v u5V u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 (by decide),
    hnot_v v01011 v01011_disjoint.2.2.2.2.2.2.1 (by decide)⟩

/-- Helper: `a01V = δ → 0` specialization of `case4B_Einv_eq` when `z ∣ p` (`evalZeroVar 2 c.p = 0`). -/
private theorem case4B_limit_a01_z_dvd_p [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q)
    (hpz0 : evalZeroVar 2 c.p = 0)
    (G_Einv : MvPolynomial (InitialVertex 4) K)
    (hGE_ev : ∀ a : InitialData 4 K, a a04V = 0 → eval a G_Einv ≠ 0 →
      let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q;
      let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t;
      let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t;
      -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3)) =
        fval (uP 2 tupleM) / fval (uP 2 tuple0) * (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) +
        fval (uP 2 tupleM) / fval (uP 2 tuple3) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) +
        fval (uP 2 tupleM) / fval (uP 2 tupleBot) *
          (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)))
    (a : InitialData 4 K) (ha04 : a a04V = 0) (ha01 : a a01V = 0)
    (hGsl : polyInVar a01V a G_Einv ≠ 0)
    (ha14 : a a14V ≠ 0) (hu5 : a u5V ≠ 0)
    (hAt01_L1 : eval (a ∘ lowerInitSub 1) c.At01 ≠ 0)
    (hp31 : eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.p) ≠ 0)
    (hqM0 : eval (upperProf Q a 2 ∘ tupleM) (evalZeroVar 2 c.q) ≠ 0)
    (hpU2_0 : eval (a ∘ upperInitMap 2 ∘ tuple0) c.p ≠ 0)
    (hpU2_B : eval (a ∘ upperInitMap 2 ∘ tupleBot) c.p ≠ 0)
    (hpL0_M : eval (a ∘ lowerInitSub 0 ∘ tupleM) c.p ≠ 0)
    (hqL0_0 : eval (a ∘ lowerInitSub 0 ∘ tuple0) c.q ≠ 0)
    (hpL4_M : eval (a ∘ lowerInitSub 4 ∘ tupleM) c.p ≠ 0)
    (hqL4_3 : eval (a ∘ lowerInitSub 4 ∘ tuple3) c.q ≠ 0) :
    let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q;
    let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t;
    let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t;
    -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3)) *
        (eval (a ∘ lowerInitSub 1) c.At01 * eval (upperProf Q a 2 ∘ tupleM) (evalZeroVar 2 c.q) *
          eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.p) * eval (lP 4 tuple3) c.q * eval (lP 4 tupleM) c.p) =
      eval (a ∘ lowerInitSub 1) c.Bstar * eval (upperProf Q a 2 ∘ tupleM) (pderiv 2 c.p) *
        eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.q) * eval (lP 4 tuple3) c.p * eval (lP 4 tupleM) c.q := by
  letI : DecidableEq K := Classical.decEq K
  let d : TopB0Data Q := c.toTopB0Data
  have hMA := d.hyp.cand.multiAffine
  have hp_fac : c.p = X 2 * pderiv 2 c.p := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar (c.hp_deg 2)
    rwa [hpz0, add_zero] at h1
  let aδ (δ : K) : InitialData 4 K := update a a01V δ
  let N1 : K := a a14V * a u5V * eval (a ∘ lowerInitSub 1) c.Bstar
  let D1_0 : K := a a14V * a u5V * eval (a ∘ lowerInitSub 1) c.At01
  let D1_1 : K := a u5V * eval (a ∘ lowerInitSub 1) c.At10 +
    a a14V * (eval (a ∘ lowerInitSub 1) c.A11 + a u5V * eval (a ∘ lowerInitSub 1) c.At11)
  have hD10_ne : D1_0 ≠ 0 := mul_ne_zero (mul_ne_zero ha14 hu5) hAt01_L1
  have hL1_fix (R : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ R.vars) (δ : K) :
      eval (aδ δ ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    dsimp only [Function.comp_apply, aδ]
    rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 u (fun e ↦ h0 (e ▸ hu))).2]
  have hz1_δ (δ : K) : lowerZ Q id (aδ δ) 1 = -(δ * N1) / (D1_0 + δ * D1_1) := by
    rw [lowerZ_id_eq hMA, d.hBeq, c.hBhat_eq, c.hA_nf]
    simp only [map_add, map_mul, eval_X,
      hL1_fix c.Bstar c.hBstar_not.2.1 δ, hL1_fix c.At10 c.hAt10_not.2.1 δ,
      hL1_fix c.At01 c.hAt01_not.2.1 δ, hL1_fix c.A11 c.hA11_not.2.1 δ,
      hL1_fix c.At11 c.hAt11_not.2.1 δ]
    dsimp only [Function.comp_apply, aδ, N1, D1_0, D1_1]
    rw [case4B_lower_coords.2.2.2.1, case4B_lower_coords.2.2.2.2.1, case4B_lower_coords.2.2.2.2.2.1,
      update_self, update_of_ne a01V_disjoint_4B.2.1.symm, update_of_ne a01V_disjoint_4B.2.2.2.2.1.symm]
    ring
  -- Constant quantities in `δ`:
  let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q
  let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t
  let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t
  let LHS : K := -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3))
  let pM1 : K := eval (uP 2 tupleM) (pderiv 2 c.p)
  let qM0 : K := eval (uP 2 tupleM) (evalZeroVar 2 c.q)
  let qM1 : K := eval (uP 2 tupleM) (pderiv 2 c.q)
  let p31 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.p)
  let q30 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.q)
  let q31 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.q)
  -- Check invariance of `U₁'`, `L₀'`, `L₄'`, `U₂'(T_0)`, `U₂'(T_bot)` in `δ`:
  have hL234_fix (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (δ : K) :
      aδ δ ∘ lowerInitSub m = a ∘ lowerInitSub m := by
    funext u; dsimp only [Function.comp_apply, aδ]
    rcases hm with rfl | rfl | rfl
    · rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).1]
    · rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.1]
    · rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.2]
  have hU1_fix (t : Fin 3 → NonTop4) (ht : ∀ i, t i ≠ w3Sub 0 ∧ t i ≠ w3Sub 3) (δ : K) :
      upperProf Q (aδ δ) 1 ∘ t = upperProf Q a 1 ∘ t := by
    funext i; dsimp only [Function.comp_apply]
    by_cases hw : Cube.weight (t i).1 ≤ 2
    · have hlt := upperInitMap_weight_lt4 1 (t i) hw
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aδ]
      rw [update_of_ne (by rw [← upperInitMap_val_of_le2 1 (t i) hw]; exact a01V_disjoint_4B.2.2.2.2.2.2.1 (t i) hw)]
    · have hw3 : Cube.weight (t i).1 = 3 := by
        have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) (t i); omega
      rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
        v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) (t i) hw3 with h | h | h | h
      · exact absurd h (ht i).1
      · rw [h, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL234_fix 2 (Or.inl rfl)]
      · rw [h, show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL234_fix 3 (Or.inr (Or.inl rfl))]
      · exact absurd h (ht i).2
  have hU2_le2_fix (t : Fin 3 → NonTop4) (hw : ∀ i, Cube.weight (t i).1 ≤ 2) (hne : ∀ i, t i ≠ tuple3 2) (δ : K) :
      upperProf Q (aδ δ) 2 ∘ t = a ∘ upperInitMap 2 ∘ t := by
    funext i; dsimp only [Function.comp_apply]
    have hlt := upperInitMap_weight_lt4 2 (t i) (hw i)
    rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (t i) (hw i)]
    dsimp only [aδ]; rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 (t i) (hw i) (hne i))]
  have hU2_t3 (δ : K) :
      upperProf Q (aδ δ) 2 ∘ tuple3 = update (a ∘ upperInitMap 2 ∘ tuple3) 2 δ := by
    funext i; dsimp only [Function.comp_apply]
    have hlt := upperInitMap_weight_lt4 2 (tuple3 i) (tuple3_le2 i)
    rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (tuple3 i) (tuple3_le2 i)]
    dsimp only [aδ]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 _ (tuple3_le2 0) (by decide))]; rfl
    · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2), update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 _ (tuple3_le2 1) (by decide))]; rfl
    · rw [update_self, case4B_lower_coords.2.2.2.2.2.2.2.2.2.2.1, update_self]
  have hU2_tM (δ : K) :
      upperProf Q (aδ δ) 2 ∘ tupleM = update (uP 2 tupleM) 2 (lowerZ Q id (aδ δ) 1) := by
    funext i; dsimp only [Function.comp_apply, uP]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2)]; dsimp only [Function.comp_apply]
      have hlt := upperInitMap_weight_lt4 2 (tupleM 0) tupleM_0_le2
      rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
      dsimp only [aδ]
      rw [update_of_ne (by rw [← upperInitMap_val_of_le2 2 (tupleM 0) tupleM_0_le2]; exact a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 _ tupleM_0_le2 (by decide))]
    · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; dsimp only [Function.comp_apply]
      rw [show tupleM 1 = upSlot 2 3 by decide,
        upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
        lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL234_fix 3 (Or.inr (Or.inl rfl))]
    · rw [update_self, show tupleM 2 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide)]
  have hL0_t_fix (t : Fin 3 → NonTop4) (ht : ∀ i, t i ≠ w3Sub 0) (δ : K) :
      aδ δ ∘ lowerInitSub 0 ∘ t = a ∘ lowerInitSub 0 ∘ t := by
    funext i; dsimp only [Function.comp_apply, aδ]
    rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 (t i) (ht i)).1]
  -- Build the cleared univariate polynomial `P_δ : Polynomial K`!
  let pD1 : Polynomial K := Polynomial.C D1_0 + Polynomial.C D1_1 * Polynomial.X
  let pQM : Polynomial K := Polynomial.C qM0 * pD1 - Polynomial.C N1 * Polynomial.X * Polynomial.C qM1
  let pQ3 : Polynomial K := Polynomial.C q30 + Polynomial.C q31 * Polynomial.X
  let c_0 : K := (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) / fval (a ∘ upperInitMap 2 ∘ tuple0)
  let c_B : K := (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) /
    fval (a ∘ upperInitMap 2 ∘ tupleBot)
  let c_4 : K := -fval (lP 4 tuple3) / fval (lP 4 tupleM)
  let P_δ : Polynomial K :=
    Polynomial.C LHS * pQM * Polynomial.C p31 -
    Polynomial.X * Polynomial.C (-N1 * pM1 * p31 * (c_0 + c_B)) -
    Polynomial.C (-N1 * pM1 * c_4) * pQ3
  have hPδ_zero : P_δ = 0 := by
    have hpD1_ne : pD1 ≠ 0 := fun h0 ↦ hD10_ne (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pD1] using this)
    have hpQM_ne : pQM ≠ 0 := fun h0 ↦ mul_ne_zero hqM0 hD10_ne (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pQM, pD1] using this)
    by_contra hPne
    let bad : Finset K := {0} ∪ (polyInVar a01V a G_Einv).roots.toFinset ∪
      pD1.roots.toFinset ∪ pQM.roots.toFinset ∪ P_δ.roots.toFinset
    obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset bad
    have hδ0 : δ ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h)))))
    have hδG : eval (aδ δ) G_Einv ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGsl).mpr (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h)))))))
    have hδD1 : D1_0 + δ * D1_1 ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpD1_ne).mpr (by
        rw [Polynomial.IsRoot.def]; simp only [pD1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h))))))
    have hδQM : qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1 ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpQM_ne).mpr (by rw [Polynomial.IsRoot.def]; simp [pQM, pD1]; linear_combination h)))))
    have ha04δ : aδ δ a04V = 0 := by dsimp only [aδ]; rw [update_of_ne a01V_disjoint_4B.1.symm, ha04]
    have heq := hGE_ev (aδ δ) ha04δ hδG
    dsimp only at heq
    rw [hU1_fix tupleM (fun i ↦ ⟨(v12Tuple_ne_excluded 3 i).2.1, (v12Tuple_ne_excluded 3 i).2.2⟩) δ,
      hU1_fix tupleBot (fun i ↦ ⟨(v12Tuple_ne_excluded 0 i).2.1, (v12Tuple_ne_excluded 0 i).2.2⟩) δ,
      hU1_fix tuple0 (fun i ↦ ⟨(v12Tuple_ne_excluded 2 i).2.1, (v12Tuple_ne_excluded 2 i).2.2⟩) δ,
      hU1_fix tuple3 (fun i ↦ ⟨(v12Tuple_ne_excluded 1 i).2.1, (v12Tuple_ne_excluded 1 i).2.2⟩) δ,
      hU2_le2_fix tuple0 tuple0_le2 (by decide) δ,
      hU2_le2_fix tupleBot tupleBot_le2 (by decide) δ,
      hU2_t3 δ, hU2_tM δ,
      hL0_t_fix tuple0 (fun i ↦ (v12Tuple_ne_excluded 2 i).2.1) δ,
      hL0_t_fix tupleM (fun i ↦ (v12Tuple_ne_excluded 3 i).2.1) δ,
      show aδ δ ∘ lowerInitSub 4 ∘ tuple3 = a ∘ lowerInitSub 4 ∘ tuple3 by rw [← Function.comp_assoc, hL234_fix 4 (Or.inr (Or.inr rfl)) δ]; rfl,
      show aδ δ ∘ lowerInitSub 4 ∘ tupleM = a ∘ lowerInitSub 4 ∘ tupleM by rw [← Function.comp_assoc, hL234_fix 4 (Or.inr (Or.inr rfl)) δ]; rfl] at heq
    have hpM_ev : eval (update (uP 2 tupleM) 2 (lowerZ Q id (aδ δ) 1)) c.p =
        (-(δ * N1) / (D1_0 + δ * D1_1)) * pM1 := by
      rw [hp_fac, map_mul, eval_X, update_self, hz1_δ,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (c.hp_deg 2))]
    have hqM_ev : eval (update (uP 2 tupleM) 2 (lowerZ Q id (aδ δ) 1)) c.q =
        (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) / (D1_0 + δ * D1_1) := by
      rw [eval_update_linear (c.hq_deg 2), hz1_δ]; dsimp only [qM0, qM1]; field_simp [hδD1]; ring
    have hp3_ev : eval (update (a ∘ upperInitMap 2 ∘ tuple3) 2 δ) c.p = δ * p31 := by
      rw [hp_fac, map_mul, eval_X, update_self,
        eval_update_of_notMem (notMem_vars_pderiv_of_degreeOf_le_one (c.hp_deg 2))]
    have hq3_ev : eval (update (a ∘ upperInitMap 2 ∘ tuple3) 2 δ) c.q = q30 + δ * q31 := by
      rw [eval_update_linear (c.hq_deg 2)]
    rw [hpM_ev, hqM_ev, hp3_ev, hq3_ev] at heq
    have hP0 : P_δ.eval δ = 0 := by
      dsimp only [P_δ, pQM, pD1, pQ3]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hdiv_inv (x y z : K) : x / (y / z) = x * z / y := by
        by_cases hz : z = 0; · subst hz; simp
        · field_simp [hz]
      change LHS = _ at heq
      have h2_simp : (-(δ * N1) / (D1_0 + δ * D1_1) * pM1 /
          ((qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) / (D1_0 + δ * D1_1))) /
          (δ * p31 / (q30 + δ * q31)) =
        (-N1 * pM1 * (q30 + δ * q31)) / ((qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) * p31) := by
        rw [hdiv_inv]; field_simp [hδ0, hδD1, hδQM, hp31]
      have h13_simp : -(δ * N1) / (D1_0 + δ * D1_1) * pM1 /
          ((qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) / (D1_0 + δ * D1_1)) =
        (δ * (-N1 * pM1)) / (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) := by
        field_simp [hδD1, hδQM]
      rw [h2_simp, h13_simp] at heq
      have heq' : LHS =
          (δ * (-N1 * pM1)) / (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) * (c_0 + c_B) +
          (-N1 * pM1 * (q30 + δ * q31)) / ((qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) * p31) * c_4 := by
        dsimp only [c_0, c_B, c_4, fval]
        have hdiv1 (x y z : K) : x / y * z = x * (z / y) := by ring
        have hdiv2 (x y z w : K) : x / y * z * w = x * (z * w / y) := by ring
        rw [hdiv1, hdiv2] at heq
        linear_combination heq
      have hmul2 : LHS * ((qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) * p31) =
          δ * (-N1 * pM1 * p31 * (c_0 + c_B)) + (-N1 * pM1 * c_4) * (q30 + δ * q31) := by
        set Qm := qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1
        have hQm_ne : Qm ≠ 0 := hδQM
        calc LHS * (Qm * p31)
            = ((δ * (-N1 * pM1)) / Qm * (c_0 + c_B) +
                (-N1 * pM1 * (q30 + δ * q31)) / (Qm * p31) * c_4) * (Qm * p31) := by rw [heq']
          _ = ((δ * (-N1 * pM1)) / Qm * Qm) * p31 * (c_0 + c_B) +
              ((-N1 * pM1 * (q30 + δ * q31)) / (Qm * p31) * (Qm * p31)) * c_4 := by ring
          _ = δ * (-N1 * pM1 * p31 * (c_0 + c_B)) + (-N1 * pM1 * c_4) * (q30 + δ * q31) := by
              rw [div_mul_cancel₀ _ hQm_ne, div_mul_cancel₀ _ (mul_ne_zero hQm_ne hp31)]; ring
      linear_combination hmul2
    exact hδ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hP0)))
  have h0 := congrArg (Polynomial.eval 0) hPδ_zero
  dsimp only [P_δ, pQM, pD1, pQ3] at h0
  simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
  -- Cancel `a a14V * a u5V` and clear `lP 4 tuple3 q` and `lP 4 tupleM p`!
  have hc4_mul : c_4 * (eval (lP 4 tuple3) c.q * eval (lP 4 tupleM) c.p) =
      -(eval (lP 4 tuple3) c.p * eval (lP 4 tupleM) c.q) := by
    dsimp only [c_4, fval]
    rw [neg_div, div_div_div_eq, neg_mul, div_mul_cancel₀ _ (mul_ne_zero hqL4_3 hpL4_M)]
  have hmul : LHS * (qM0 * D1_0) * p31 * (eval (lP 4 tuple3) c.q * eval (lP 4 tupleM) c.p) -
      N1 * pM1 * q30 * (eval (lP 4 tuple3) c.p * eval (lP 4 tupleM) c.q) = 0 := by
    linear_combination (eval (lP 4 tuple3) c.q * eval (lP 4 tupleM) c.p) * h0 - (N1 * pM1 * q30) * hc4_mul
  dsimp only [N1, D1_0, LHS, pM1, qM0, p31, q30] at hmul
  have hfac : (a a14V * a u5V) *
      (-(eval (uP 1 tupleM) c.p / eval (uP 1 tupleM) c.q * (eval (uP 1 tupleBot) c.p / eval (uP 1 tupleBot) c.q)) /
          (eval (uP 1 tuple0) c.p / eval (uP 1 tuple0) c.q * (eval (uP 1 tuple3) c.p / eval (uP 1 tuple3) c.q)) *
        (eval (a ∘ lowerInitSub 1) c.At01 * eval (uP 2 tupleM) (evalZeroVar 2 c.q) *
          eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.p) * eval (lP 4 tuple3) c.q * eval (lP 4 tupleM) c.p) -
      eval (a ∘ lowerInitSub 1) c.Bstar * eval (uP 2 tupleM) (pderiv 2 c.p) *
        eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.q) * eval (lP 4 tuple3) c.p * eval (lP 4 tupleM) c.q) = 0 := by
    linear_combination hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero ha14 hu5))

/-- Helper: `a01V = δ → 0` specialization of `case4B_Einv_eq` when `z ∤ p` (`evalZeroVar 2 c.p ≠ 0`). -/
private theorem case4B_limit_a01_z_not_dvd_p [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q)
    (G_Einv : MvPolynomial (InitialVertex 4) K)
    (hGE_ev : ∀ a : InitialData 4 K, a a04V = 0 → eval a G_Einv ≠ 0 →
      let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q;
      let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t;
      let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t;
      -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3)) =
        fval (uP 2 tupleM) / fval (uP 2 tuple0) * (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) +
        fval (uP 2 tupleM) / fval (uP 2 tuple3) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) +
        fval (uP 2 tupleM) / fval (uP 2 tupleBot) *
          (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)))
    (a : InitialData 4 K) (ha04 : a a04V = 0) (ha01 : a a01V = 0)
    (hGsl : polyInVar a01V a G_Einv ≠ 0)
    (ha14 : a a14V ≠ 0) (hu5 : a u5V ≠ 0)
    (hAt01_L1 : eval (a ∘ lowerInitSub 1) c.At01 ≠ 0)
    (hp30 : eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.p) ≠ 0)
    (hqM0 : eval (upperProf Q a 2 ∘ tupleM) (evalZeroVar 2 c.q) ≠ 0) :
    let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q;
    let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t;
    let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t;
    let fM2_0 : K := eval (uP 2 tupleM) (evalZeroVar 2 c.p) / eval (uP 2 tupleM) (evalZeroVar 2 c.q);
    let f32_0 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.p) /
      eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.q);
    -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3)) =
      fM2_0 / fval (a ∘ upperInitMap 2 ∘ tuple0) * (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) +
      fM2_0 / f32_0 * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) +
      fM2_0 / fval (a ∘ upperInitMap 2 ∘ tupleBot) *
        (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) := by
  letI : DecidableEq K := Classical.decEq K
  let d : TopB0Data Q := c.toTopB0Data
  have hMA := d.hyp.cand.multiAffine
  let aδ (δ : K) : InitialData 4 K := update a a01V δ
  let N1 : K := a a14V * a u5V * eval (a ∘ lowerInitSub 1) c.Bstar
  let D1_0 : K := a a14V * a u5V * eval (a ∘ lowerInitSub 1) c.At01
  let D1_1 : K := a u5V * eval (a ∘ lowerInitSub 1) c.At10 +
    a a14V * (eval (a ∘ lowerInitSub 1) c.A11 + a u5V * eval (a ∘ lowerInitSub 1) c.At11)
  have hD10_ne : D1_0 ≠ 0 := mul_ne_zero (mul_ne_zero ha14 hu5) hAt01_L1
  have hL1_fix (R : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ R.vars) (δ : K) :
      eval (aδ δ ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R := by
    refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
    dsimp only [Function.comp_apply, aδ]
    rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 u (fun e ↦ h0 (e ▸ hu))).2]
  have hz1_δ (δ : K) : lowerZ Q id (aδ δ) 1 = -(δ * N1) / (D1_0 + δ * D1_1) := by
    rw [lowerZ_id_eq hMA, d.hBeq, c.hBhat_eq, c.hA_nf]
    simp only [map_add, map_mul, eval_X,
      hL1_fix c.Bstar c.hBstar_not.2.1 δ, hL1_fix c.At10 c.hAt10_not.2.1 δ,
      hL1_fix c.At01 c.hAt01_not.2.1 δ, hL1_fix c.A11 c.hA11_not.2.1 δ,
      hL1_fix c.At11 c.hAt11_not.2.1 δ]
    dsimp only [Function.comp_apply, aδ, N1, D1_0, D1_1]
    rw [case4B_lower_coords.2.2.2.1, case4B_lower_coords.2.2.2.2.1, case4B_lower_coords.2.2.2.2.2.1,
      update_self, update_of_ne a01V_disjoint_4B.2.1.symm, update_of_ne a01V_disjoint_4B.2.2.2.2.1.symm]
    ring
  let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q
  let uP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := upperProf Q a r ∘ t
  let lP (r : Fin 5) (t : Fin 3 → NonTop4) : Fin 3 → K := a ∘ lowerInitSub r ∘ t
  let LHS : K := -(fval (uP 1 tupleM) * fval (uP 1 tupleBot)) / (fval (uP 1 tuple0) * fval (uP 1 tuple3))
  let pM0 : K := eval (uP 2 tupleM) (evalZeroVar 2 c.p)
  let pM1 : K := eval (uP 2 tupleM) (pderiv 2 c.p)
  let qM0 : K := eval (uP 2 tupleM) (evalZeroVar 2 c.q)
  let qM1 : K := eval (uP 2 tupleM) (pderiv 2 c.q)
  let p30 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.p)
  let p31 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.p)
  let q30 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (evalZeroVar 2 c.q)
  let q31 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) (pderiv 2 c.q)
  let c_0 : K := (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) / fval (a ∘ upperInitMap 2 ∘ tuple0)
  let c_B : K := (-fval (lP 0 tuple0) / fval (lP 0 tupleM)) * (-fval (lP 4 tuple3) / fval (lP 4 tupleM)) /
    fval (a ∘ upperInitMap 2 ∘ tupleBot)
  let c_4 : K := -fval (lP 4 tuple3) / fval (lP 4 tupleM)
  let pD1 : Polynomial K := Polynomial.C D1_0 + Polynomial.C D1_1 * Polynomial.X
  let pPM : Polynomial K := Polynomial.C pM0 * pD1 - Polynomial.C N1 * Polynomial.X * Polynomial.C pM1
  let pQM : Polynomial K := Polynomial.C qM0 * pD1 - Polynomial.C N1 * Polynomial.X * Polynomial.C qM1
  let pP3 : Polynomial K := Polynomial.C p30 + Polynomial.C p31 * Polynomial.X
  let pQ3 : Polynomial K := Polynomial.C q30 + Polynomial.C q31 * Polynomial.X
  let P_δ : Polynomial K :=
    Polynomial.C LHS * pQM * pP3 - pPM * pP3 * Polynomial.C (c_0 + c_B) - pPM * pQ3 * Polynomial.C c_4
  have hPδ_zero : P_δ = 0 := by
    have hpD1_ne : pD1 ≠ 0 := fun h0 ↦ hD10_ne (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pD1] using this)
    have hpQM_ne : pQM ≠ 0 := fun h0 ↦ mul_ne_zero hqM0 hD10_ne (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pQM, pD1] using this)
    have hpP3_ne : pP3 ≠ 0 := fun h0 ↦ hp30 (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pP3] using this)
    by_contra hPne
    let bad : Finset K := (polyInVar a01V a G_Einv).roots.toFinset ∪
      pD1.roots.toFinset ∪ pQM.roots.toFinset ∪ pP3.roots.toFinset ∪ P_δ.roots.toFinset
    obtain ⟨δ, hδ⟩ := Infinite.exists_notMem_finset bad
    have hδG : eval (aδ δ) G_Einv ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGsl).mpr (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h)))))))
    have hδD1 : D1_0 + δ * D1_1 ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpD1_ne).mpr (by rw [Polynomial.IsRoot.def]; simp only [pD1, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h)))))))
    have hδQM : qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1 ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpQM_ne).mpr (by rw [Polynomial.IsRoot.def]; simp only [pQM, pD1, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h))))))
    have hδP3 : p30 + δ * p31 ≠ 0 := fun h ↦ hδ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpP3_ne).mpr (by rw [Polynomial.IsRoot.def]; simp only [pP3, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h)))))
    have ha04δ : aδ δ a04V = 0 := by dsimp only [aδ]; rw [update_of_ne a01V_disjoint_4B.1.symm, ha04]
    have heq := hGE_ev (aδ δ) ha04δ hδG
    dsimp only at heq
    have hL234_fix (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) : aδ δ ∘ lowerInitSub m = a ∘ lowerInitSub m := by
      funext u; dsimp only [Function.comp_apply, aδ]
      rcases hm with rfl | rfl | rfl
      · rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).1]
      · rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.1]
      · rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.2]
    have hU1_fix (t : Fin 3 → NonTop4) (ht : ∀ i, t i ≠ w3Sub 0 ∧ t i ≠ w3Sub 3) :
        upperProf Q (aδ δ) 1 ∘ t = upperProf Q a 1 ∘ t := by
      funext i; dsimp only [Function.comp_apply]
      by_cases hw : Cube.weight (t i).1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 (t i) hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [aδ]
        rw [update_of_ne (by rw [← upperInitMap_val_of_le2 1 (t i) hw]; exact a01V_disjoint_4B.2.2.2.2.2.2.1 (t i) hw)]
      · have hw3 : Cube.weight (t i).1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) (t i); omega
        rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) (t i) hw3 with h | h | h | h
        · exact absurd h (ht i).1
        · rw [h, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL234_fix 2 (Or.inl rfl)]
        · rw [h, show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL234_fix 3 (Or.inr (Or.inl rfl))]
        · exact absurd h (ht i).2
    have hU2_le2_fix (t : Fin 3 → NonTop4) (hw : ∀ i, Cube.weight (t i).1 ≤ 2) (hne : ∀ i, t i ≠ tuple3 2) :
        upperProf Q (aδ δ) 2 ∘ t = a ∘ upperInitMap 2 ∘ t := by
      funext i; dsimp only [Function.comp_apply]
      have hlt := upperInitMap_weight_lt4 2 (t i) (hw i)
      rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (t i) (hw i)]
      dsimp only [aδ]; rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 (t i) (hw i) (hne i))]
    have hU2_t3 : upperProf Q (aδ δ) 2 ∘ tuple3 = update (a ∘ upperInitMap 2 ∘ tuple3) 2 δ := by
      funext i; dsimp only [Function.comp_apply]
      have hlt := upperInitMap_weight_lt4 2 (tuple3 i) (tuple3_le2 i)
      rw [upperProf_of_lt _ _ _ _ hlt, ← upperInitMap_val_of_le2 2 (tuple3 i) (tuple3_le2 i)]
      dsimp only [aδ]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 _ (tuple3_le2 0) (by decide))]; rfl
      · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2), update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 _ (tuple3_le2 1) (by decide))]; rfl
      · rw [update_self, case4B_lower_coords.2.2.2.2.2.2.2.2.2.2.1, update_self]
    have hU2_tM : upperProf Q (aδ δ) 2 ∘ tupleM = update (uP 2 tupleM) 2 (lowerZ Q id (aδ δ) 1) := by
      funext i; dsimp only [Function.comp_apply, uP]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2)]; dsimp only [Function.comp_apply]
        have hlt := upperInitMap_weight_lt4 2 (tupleM 0) tupleM_0_le2
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [aδ]
        rw [update_of_ne (by rw [← upperInitMap_val_of_le2 2 (tupleM 0) tupleM_0_le2]; exact a01V_disjoint_4B.2.2.2.2.2.2.2.2.2 _ tupleM_0_le2 (by decide))]
      · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2)]; dsimp only [Function.comp_apply]
        rw [show tupleM 1 = upSlot 2 3 by decide,
          upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL234_fix 3 (Or.inr (Or.inl rfl))]
      · rw [update_self, show tupleM 2 = upSlot 2 1 by decide, upperProf_upSlot Q _ (by decide)]
    have hL0_t_fix (t : Fin 3 → NonTop4) (ht : ∀ i, t i ≠ w3Sub 0) :
        aδ δ ∘ lowerInitSub 0 ∘ t = a ∘ lowerInitSub 0 ∘ t := by
      funext i; dsimp only [Function.comp_apply, aδ]
      rw [update_of_ne (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 (t i) (ht i)).1]
    rw [hU1_fix tupleM (fun i ↦ ⟨(v12Tuple_ne_excluded 3 i).2.1, (v12Tuple_ne_excluded 3 i).2.2⟩),
      hU1_fix tupleBot (fun i ↦ ⟨(v12Tuple_ne_excluded 0 i).2.1, (v12Tuple_ne_excluded 0 i).2.2⟩),
      hU1_fix tuple0 (fun i ↦ ⟨(v12Tuple_ne_excluded 2 i).2.1, (v12Tuple_ne_excluded 2 i).2.2⟩),
      hU1_fix tuple3 (fun i ↦ ⟨(v12Tuple_ne_excluded 1 i).2.1, (v12Tuple_ne_excluded 1 i).2.2⟩),
      hU2_le2_fix tuple0 tuple0_le2 (by decide),
      hU2_le2_fix tupleBot tupleBot_le2 (by decide),
      hU2_t3, hU2_tM,
      hL0_t_fix tuple0 (fun i ↦ (v12Tuple_ne_excluded 2 i).2.1),
      hL0_t_fix tupleM (fun i ↦ (v12Tuple_ne_excluded 3 i).2.1),
      show aδ δ ∘ lowerInitSub 4 ∘ tuple3 = a ∘ lowerInitSub 4 ∘ tuple3 by rw [← Function.comp_assoc, hL234_fix 4 (Or.inr (Or.inr rfl))]; rfl,
      show aδ δ ∘ lowerInitSub 4 ∘ tupleM = a ∘ lowerInitSub 4 ∘ tupleM by rw [← Function.comp_assoc, hL234_fix 4 (Or.inr (Or.inr rfl))]; rfl] at heq
    have hpM_ev : eval (update (uP 2 tupleM) 2 (lowerZ Q id (aδ δ) 1)) c.p =
        (pM0 * (D1_0 + δ * D1_1) - N1 * δ * pM1) / (D1_0 + δ * D1_1) := by
      rw [eval_update_linear (c.hp_deg 2), hz1_δ]; dsimp only [pM0, pM1]; field_simp [hδD1]; ring
    have hqM_ev : eval (update (uP 2 tupleM) 2 (lowerZ Q id (aδ δ) 1)) c.q =
        (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) / (D1_0 + δ * D1_1) := by
      rw [eval_update_linear (c.hq_deg 2), hz1_δ]; dsimp only [qM0, qM1]; field_simp [hδD1]; ring
    have hp3_ev : eval (update (a ∘ upperInitMap 2 ∘ tuple3) 2 δ) c.p = p30 + δ * p31 := by
      rw [eval_update_linear (c.hp_deg 2)]
    have hq3_ev : eval (update (a ∘ upperInitMap 2 ∘ tuple3) 2 δ) c.q = q30 + δ * q31 := by
      rw [eval_update_linear (c.hq_deg 2)]
    rw [hpM_ev, hqM_ev, hp3_ev, hq3_ev] at heq
    have hP0 : P_δ.eval δ = 0 := by
      dsimp only [P_δ, pPM, pQM, pD1, pP3, pQ3]
      simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have hdiv_inv (x y z : K) : x / (y / z) = x * z / y := by
        by_cases hz : z = 0; · subst hz; simp
        · field_simp [hz]
      have hM_simp : ((pM0 * (D1_0 + δ * D1_1) - N1 * δ * pM1) / (D1_0 + δ * D1_1)) /
          ((qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) / (D1_0 + δ * D1_1)) =
        (pM0 * (D1_0 + δ * D1_1) - N1 * δ * pM1) / (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) := by
        field_simp [hδD1, hδQM]
      change LHS = _ at heq
      rw [hM_simp, hdiv_inv _ (p30 + δ * p31)] at heq
      have heq' : LHS =
          (pM0 * (D1_0 + δ * D1_1) - N1 * δ * pM1) / (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) * (c_0 + c_B) +
          (pM0 * (D1_0 + δ * D1_1) - N1 * δ * pM1) / (qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1) *
            (q30 + δ * q31) / (p30 + δ * p31) * c_4 := by
        dsimp only [c_0, c_B, c_4, fval]
        have hdiv1 (x y z : K) : x / y * z = x * (z / y) := by ring
        have hdiv2 (x y z w : K) : x / y * z * w = x * (z * w / y) := by ring
        rw [hdiv1, hdiv2] at heq
        linear_combination heq
      set Pm := pM0 * (D1_0 + δ * D1_1) - N1 * δ * pM1
      set Qm := qM0 * (D1_0 + δ * D1_1) - N1 * δ * qM1
      set P3 := p30 + δ * p31
      set Q3 := q30 + δ * q31
      have hQm_ne : Qm ≠ 0 := hδQM
      have hP3_ne : P3 ≠ 0 := hδP3
      have hm : LHS * (Qm * P3) = Pm * P3 * (c_0 + c_B) + Pm * Q3 * c_4 := by
        calc LHS * (Qm * P3)
            = (Pm / Qm * (c_0 + c_B) + Pm / Qm * Q3 / P3 * c_4) * (Qm * P3) := by rw [heq']
          _ = (Pm / Qm * Qm) * P3 * (c_0 + c_B) + (Pm / Qm * Qm) * (Q3 / P3 * P3) * c_4 := by ring
          _ = Pm * P3 * (c_0 + c_B) + Pm * Q3 * c_4 := by
              rw [div_mul_cancel₀ _ hQm_ne, div_mul_cancel₀ _ hP3_ne]
      have hmul_eq : LHS * (qM0 * (D1_0 + D1_1 * δ) - N1 * δ * qM1) * (p30 + p31 * δ) -
          (pM0 * (D1_0 + D1_1 * δ) - N1 * δ * pM1) * (p30 + p31 * δ) * (c_0 + c_B) -
          (pM0 * (D1_0 + D1_1 * δ) - N1 * δ * pM1) * (q30 + q31 * δ) * c_4 = 0 := by
        have hPm : pM0 * (D1_0 + D1_1 * δ) - N1 * δ * pM1 = Pm := by dsimp only [Pm]; ring
        have hQm : qM0 * (D1_0 + D1_1 * δ) - N1 * δ * qM1 = Qm := by dsimp only [Qm]; ring
        have hP3' : p30 + p31 * δ = P3 := by dsimp only [P3]; ring
        have hQ3' : q30 + q31 * δ = Q3 := by dsimp only [Q3]; ring
        rw [hPm, hQm, hP3', hQ3']; linear_combination hm
      exact hmul_eq
    exact hδ (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPne).mpr hP0)))
  have h0 := congrArg (Polynomial.eval 0) hPδ_zero
  dsimp only [P_δ, pPM, pQM, pD1, pP3, pQ3] at h0
  simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0
  have hfac : D1_0 * (LHS * qM0 * p30 - pM0 * p30 * (c_0 + c_B) - pM0 * q30 * c_4) = 0 := by
    linear_combination h0
  have hsub : LHS * (qM0 * p30) = pM0 * p30 * (c_0 + c_B) + pM0 * q30 * c_4 := by
    linear_combination (mul_eq_zero.mp hfac).resolve_left hD10_ne
  have hgoal_mul : LHS * (qM0 * p30) =
      ((pM0 / qM0) * (c_0 + c_B) + (pM0 / qM0) / (p30 / q30) * c_4) * (qM0 * p30) := by
    have hdiv_inv (x y z : K) : x / (y / z) = x * z / y := by
      by_cases hz : z = 0; · subst hz; simp
      · field_simp [hz]
    rw [hdiv_inv _ p30 q30]
    calc LHS * (qM0 * p30) = pM0 * p30 * (c_0 + c_B) + pM0 * q30 * c_4 := hsub
      _ = (pM0 / qM0 * qM0) * p30 * (c_0 + c_B) + (pM0 / qM0 * qM0) * (q30 / p30 * p30) * c_4 := by
          rw [div_mul_cancel₀ _ hqM0, div_mul_cancel₀ _ hp30]
      _ = ((pM0 / qM0) * (c_0 + c_B) + pM0 / qM0 * q30 / p30 * c_4) * (qM0 * p30) := by ring
  have hmain := mul_right_cancel₀ (mul_ne_zero hqM0 hp30) hgoal_mul
  dsimp only [LHS, pM0, qM0, p30, q30, c_0, c_B, c_4, fval] at hmain
  linear_combination hmain

set_option maxHeartbeats 800000 in
/-- **Step 2.1 (`z`-Independence of `f = p/q`):** Under `Case4BData d`, both `p` and `q` are
independent of their 3rd variable `2` (`2 ∉ c.p.vars ∧ 2 ∉ c.q.vars`). -/
theorem case4B_indep_z [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q) :
    (2 : Fin 3) ∉ c.p.vars ∧ (2 : Fin 3) ∉ c.q.vars := by
  letI : DecidableEq K := Classical.decEq K
  let d : TopB0Data Q := c.toTopB0Data
  have hMA := d.hyp.cand.multiAffine
  have hqz0_ne : evalZeroVar 2 c.q ≠ 0 := (case4B_evalZeroVar_q_ne_zero c).2
  obtain ⟨G_Einv, hGE_ne, hGE_a04, hGE_ev⟩ := exists_case4B_Einv_guard c
  obtain ⟨G1, hG1_ne, hG1_a01, hG1_sub, hG1_ev⟩ := exists_slice_guard_ne_zero a01V hGE_ne
  have hG1_a04 : a04V ∉ G1.vars := fun h ↦ hGE_a04 (hG1_sub h)
  obtain ⟨G2, hG2_ne, hG2_u5, hG2_sub, hG2_ev⟩ := exists_slice_guard_ne_zero u5V hG1_ne
  have hG2_a04 : a04V ∉ G2.vars := fun h ↦ hG1_a04 (hG2_sub h)
  have hG2_a01 : a01V ∉ G2.vars := fun h ↦ hG1_a01 (hG2_sub h)
  -- Helper for `evalZeroVar a04V (numU01 1 (rename t R))` being nonzero and `(a04V, a01V, u5V)`-free:
  have hU1_fac (b : Fin 4) (R : MvPolynomial (Fin 3) K) (hRne : R ≠ 0) (hRdeg : ∀ i, R.degreeOf i ≤ 1) :
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R)) ≠ 0 ∧
        a04V ∉ (evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R))).vars ∧
        a01V ∉ (evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R))).vars ∧
        u5V ∉ (evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R))).vars := by
    have hinj : Injective (v12Tuple b) := fun i j h ↦ congrArg Prod.snd (v12Tuple_injective (a₁ := (b, i)) (a₂ := (b, j)) h)
    have hFne : rename (v12Tuple b) R ≠ 0 := fun h0 ↦ hRne (rename_injective _ hinj (h0.trans (map_zero _).symm))
    have hFdeg : ∀ u, (rename (v12Tuple b) R).degreeOf u ≤ 1 := fun u ↦ by
      by_cases hu : ∃ i : Fin 3, v12Tuple b i = u
      · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective hinj]; exact hRdeg i
      · rw [notMem_vars_iff_degreeOf_eq_zero.mp (fun hm ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩)]
        exact Nat.zero_le 1
    have hFnot : w12Sub ∉ (rename (v12Tuple b) R).vars ∧ w3Sub 0 ∉ (rename (v12Tuple b) R).vars ∧
        w3Sub 3 ∉ (rename (v12Tuple b) R).vars := by
      refine ⟨?_, ?_, ?_⟩ <;>
      · intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
        first | exact (v12Tuple_ne_excluded b i).1 hi | exact (v12Tuple_ne_excluded b i).2.1 hi | exact (v12Tuple_ne_excluded b i).2.2 hi
    have hne : evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R)) ≠ 0 := by
      obtain ⟨a, ha0, ha⟩ := numU01_ne_zero_on_S0 d (Or.inr rfl) hFne hFdeg hFnot.1 hFnot.2.1 hFnot.2.2
        (S₀ := {a04V}) (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
      intro h0'; apply ha
      have h1 := congrArg (MvPolynomial.eval a) h0'
      rw [map_zero, eval_evalZeroVar,
        show update a a04V 0 = a by rw [← ha0 a04V (Finset.mem_singleton_self _), update_eq_self]] at h1
      exact h1
    have hnot_v (w : InitialVertex 4) (hL2 : ∀ u, lowerInitSub 2 u ≠ w) (hL3 : ∀ u, lowerInitSub 3 u ≠ w)
        (hU1 : ∀ u : NonTop4, Cube.weight u.1 ≤ 2 → upperInitMap 1 u ≠ w) :
        w ∉ (evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R))).vars := by
      intro hm; have hm' := vars_evalZeroVar_subset a04V _ hm
      dsimp only [numU01] at hm'
      rw [lowerA4_eq_rename_topASub hMA, lowerA4_eq_rename_topASub hMA,
        lowerB4_eq_rename_topBSub hMA, lowerB4_eq_rename_topBSub hMA] at hm'
      have hL (m : Fin 5) (hLm : ∀ u, lowerInitSub m u ≠ w) (P : MvPolynomial NonTop4 K) :
          w ∉ (rename (lowerInitSub m) P).vars := fun h ↦ by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h); exact hLm u hu
      have hU (P : MvPolynomial NonTop4 K) (h0 : w3Sub 0 ∉ P.vars) (h1 : w3Sub 1 ∉ P.vars)
          (h2 : w3Sub 2 ∉ P.vars) (h3 : w3Sub 3 ∉ P.vars) :
          w ∉ (rename (upperInitMap 1) P).vars := fun h ↦ by
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
        have hw : Cube.weight u.1 ≤ 2 := by
          by_contra hgt
          have hw3 : Cube.weight u.1 = 3 := by
            have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
            v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3 with rfl | rfl | rfl | rfl
          · exact h0 hu
          · exact h1 hu
          · exact h2 hu
          · exact h3 hu
        exact hU1 u hw heq
      have hnot_mul (P Q' : MvPolynomial (InitialVertex 4) K) (h1 : w ∉ P.vars) (h2 : w ∉ Q'.vars) :
          w ∉ (P * Q').vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim h1 h2
      have hnot_sub (P Q' : MvPolynomial (InitialVertex 4) K) (h1 : w ∉ P.vars) (h2 : w ∉ Q'.vars) :
          w ∉ (P - Q').vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h)).elim h1 h2
      have hnot_add (P Q' : MvPolynomial (InitialVertex 4) K) (h1 : w ∉ P.vars) (h2 : w ∉ Q'.vars) :
          w ∉ (P + Q').vars := fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ h)).elim h1 h2
      refine (hnot_add _ _ (hnot_sub _ _ (hnot_sub _ _ ?_ ?_) ?_) ?_) hm'
      · exact hnot_mul _ _ (hnot_mul _ _ (hL 2 hL2 _) (hL 3 hL3 _)) (hU _
          (fun h ↦ hFnot.2.1 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h)))
          (notMem_vars_evalZeroVar _ _)
          (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ h))
          (fun h ↦ hFnot.2.2 (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ h))))
      · exact hnot_mul _ _ (hnot_mul _ _ (hL 2 hL2 _) (hL 3 hL3 _)) (hU _
          (fun h ↦ hFnot.2.1 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h)))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hFdeg _)))
          (fun h ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ h))
          (fun h ↦ hFnot.2.2 (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ h))))
      · exact hnot_mul _ _ (hnot_mul _ _ (hL 2 hL2 _) (hL 3 hL3 _)) (hU _
          (fun h ↦ hFnot.2.1 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h)))
          (notMem_vars_evalZeroVar _ _)
          (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_evalZeroVar_subset _ _ h))
          (fun h ↦ hFnot.2.2 (vars_pderiv_sub _ _ (vars_evalZeroVar_subset _ _ h))))
      · exact hnot_mul _ _ (hnot_mul _ _ (hL 2 hL2 _) (hL 3 hL3 _)) (hU _
          (fun h ↦ hFnot.2.1 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h)))
          (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hFdeg _)))
          (fun h ↦ notMem_vars_pderiv_of_degreeOf_le_one (hFdeg _) (vars_pderiv_sub _ _ h))
          (fun h ↦ hFnot.2.2 (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ h))))
    exact ⟨hne, notMem_vars_evalZeroVar a04V _,
      hnot_v a01V (fun u ↦ (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).1)
        (fun u ↦ (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.1) a01V_disjoint_4B.2.2.2.2.2.2.1,
      hnot_v u5V u5V_disjoint_4B.2.2.2.2.2.2.2.1 u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u5V_disjoint_4B.2.2.2.2.2.2.1⟩
  by_cases hpz0 : evalZeroVar 2 c.p = 0
  · -- **Subcase 1 (`z ∣ p`):** Derive `False` by `a01V → 0` and varying `u5V = t → 0`!
    exfalso
    let p_t : MvPolynomial (Fin 3) K := pderiv 2 c.p
    let q_0 : MvPolynomial (Fin 3) K := evalZeroVar 2 c.q
    have hp_fac : c.p = X 2 * p_t := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (c.hp_deg 2)
      rwa [hpz0, add_zero] at h1
    have hpt_ne : p_t ≠ 0 := fun h0 ↦ c.hp_ne (by rw [hp_fac, h0, mul_zero])
    have hpt_not2 : (2 : Fin 3) ∉ p_t.vars := notMem_vars_pderiv_of_degreeOf_le_one (c.hp_deg 2)
    have hq0_not2 : (2 : Fin 3) ∉ q_0.vars := notMem_vars_evalZeroVar 2 c.q
    have hpt_deg : ∀ i : Fin 3, p_t.degreeOf i ≤ 1 := fun i ↦ (degreeOf_pderiv_le 2 i c.p).trans (c.hp_deg i)
    have hq0_deg : ∀ i : Fin 3, q_0.degreeOf i ≤ 1 := fun i ↦ (degreeOf_evalZeroVar_le 2 i c.q).trans (c.hq_deg i)
    have hS8_pt := numU2_S8_tupleM_ne_zero d hpt_ne hpt_deg hpt_not2
    have hS8_q0 := numU2_S8_tupleM_ne_zero d hqz0_ne hq0_deg hq0_not2
    -- Build the `(a04V, a01V, u5V)`-free nonzero guard `G_sub1`!
    let facs1 : List (MvPolynomial (InitialVertex 4) K) := [
      G2, X a14V,
      rename (lowerInitSub 1) c.Bstar,
      rename (lowerInitSub 1) c.At01,
      rename (lowerInitSub 2) (topASub Q),
      rename (lowerInitSub 3) (topASub Q),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleM c.p)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleM c.q)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleBot c.p)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tupleBot c.q)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tuple0 c.p)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tuple0 c.q)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tuple3 c.p)),
      evalZeroVar a04V (numU01 (Q := Q) 1 (rename tuple3 c.q)),
      rename (upperInitMap 2 ∘ tuple3) p_t,
      rename (upperInitMap 2 ∘ tuple3) q_0,
      numU2_S8 (Q := Q) (rename tupleM p_t),
      numU2_S8 (Q := Q) (rename tupleM q_0),
      rename (upperInitMap 2 ∘ tuple0) c.p,
      rename (upperInitMap 2 ∘ tupleBot) p_t,
      rename (lowerInitSub 0 ∘ tupleM) c.p,
      rename (lowerInitSub 0 ∘ tuple0) c.q,
      rename (lowerInitSub 4 ∘ tupleM) c.p,
      rename (lowerInitSub 4 ∘ tupleM) c.q,
      rename (lowerInitSub 4 ∘ tuple3) p_t,
      rename (lowerInitSub 4 ∘ tuple3) q_0]
    have hinj_U2_t3 : Injective (upperInitMap 2 ∘ tuple3) := fun i j h ↦
      tuple3_injective (upperInitMap_inj_on_le2 2 _ _ (tuple3_le2 i) (tuple3_le2 j) h)
    have hinj_U2_t0 : Injective (upperInitMap 2 ∘ tuple0) := fun i j h ↦
      tuple0_injective (upperInitMap_inj_on_le2 2 _ _ (tuple0_le2 i) (tuple0_le2 j) h)
    have hinj_U2_tB : Injective (upperInitMap 2 ∘ tupleBot) := fun i j h ↦
      tupleBot_injective (upperInitMap_inj_on_le2 2 _ _ (tupleBot_le2 i) (tupleBot_le2 j) h)
    have hfac1_ne : ∀ P ∈ facs1, P ≠ 0 := by
      intro P hP
      simp only [facs1, List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hG2_ne
      · exact X_ne_zero _
      · exact fun h0 ↦ c.hBstar_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ c.hAt01_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
      · exact (hU1_fac 3 c.p c.hp_ne c.hp_deg).1
      · exact (hU1_fac 3 c.q c.hq_ne c.hq_deg).1
      · exact (hU1_fac 0 c.p c.hp_ne c.hp_deg).1
      · exact (hU1_fac 0 c.q c.hq_ne c.hq_deg).1
      · exact (hU1_fac 2 c.p c.hp_ne c.hp_deg).1
      · exact (hU1_fac 2 c.q c.hq_ne c.hq_deg).1
      · exact (hU1_fac 1 c.p c.hp_ne c.hp_deg).1
      · exact (hU1_fac 1 c.q c.hq_ne c.hq_deg).1
      · exact fun h0 ↦ hpt_ne (rename_injective _ hinj_U2_t3 (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ hqz0_ne (rename_injective _ hinj_U2_t3 (h0.trans (map_zero _).symm))
      · exact hS8_pt.1
      · exact hS8_q0.1
      · exact fun h0 ↦ c.hp_ne (rename_injective _ hinj_U2_t0 (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ hpt_ne (rename_injective _ hinj_U2_tB (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ c.hp_ne (rename_injective _ ((lowerInitSub_injective 0).comp tupleM_injective) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ c.hq_ne (rename_injective _ ((lowerInitSub_injective 0).comp tuple0_injective) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ c.hp_ne (rename_injective _ ((lowerInitSub_injective 4).comp tupleM_injective) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ c.hq_ne (rename_injective _ ((lowerInitSub_injective 4).comp tupleM_injective) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ hpt_ne (rename_injective _ ((lowerInitSub_injective 4).comp tuple3_injective) (h0.trans (map_zero _).symm))
      · exact fun h0 ↦ hqz0_ne (rename_injective _ ((lowerInitSub_injective 4).comp tuple3_injective) (h0.trans (map_zero _).symm))
    have hfac1_not : ∀ P ∈ facs1, a04V ∉ P.vars ∧ a01V ∉ P.vars ∧ u5V ∉ P.vars := by
      intro P hP
      have hren3_not (f : Fin 3 → InitialVertex 4) (R : MvPolynomial (Fin 3) K)
          (h0 : ∀ i ∈ R.vars, f i ≠ a04V) (h1 : ∀ i ∈ R.vars, f i ≠ a01V) (h2 : ∀ i ∈ R.vars, f i ≠ u5V) :
          a04V ∉ (rename f R).vars ∧ a01V ∉ (rename f R).vars ∧ u5V ∉ (rename f R).vars := by
        refine ⟨?_, ?_, ?_⟩ <;>
        · intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
          first | exact h0 i hi heq | exact h1 i hi heq | exact h2 i hi heq
      simp only [facs1, List.mem_cons, List.mem_nil_iff, or_false] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hG2_a04, hG2_a01, hG2_u5⟩
      · simp [MvPolynomial.vars_X, (by decide : a04V ≠ a14V), (by decide : a01V ≠ a14V), (by decide : u5V ≠ a14V)]
      · refine ⟨?_, ?_, ?_⟩ <;> (intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm))
        · exact a04_not_L123 1 (Or.inl rfl) u heq
        · exact (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hBstar_not.2.1 (e ▸ hu))).2 heq
        · exact (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hBstar_not.1 (e ▸ hu))).2 heq
      · refine ⟨?_, ?_, ?_⟩ <;> (intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm))
        · exact a04_not_L123 1 (Or.inl rfl) u heq
        · exact (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hAt01_not.2.1 (e ▸ hu))).2 heq
        · exact (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hAt01_not.1 (e ▸ hu))).2 heq
      · refine ⟨?_, ?_, ?_⟩ <;> (intro hm; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm))
        · exact a04_not_L123 2 (Or.inr (Or.inl rfl)) u heq
        · exact (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).1 heq
        · exact u5V_disjoint_4B.2.2.2.2.2.2.2.1 u heq
      · refine ⟨?_, ?_, ?_⟩ <;> (intro hm; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm))
        · exact a04_not_L123 3 (Or.inr (Or.inr rfl)) u heq
        · exact (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.1 heq
        · exact u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u heq
      · exact (hU1_fac 3 c.p c.hp_ne c.hp_deg).2
      · exact (hU1_fac 3 c.q c.hq_ne c.hq_deg).2
      · exact (hU1_fac 0 c.p c.hp_ne c.hp_deg).2
      · exact (hU1_fac 0 c.q c.hq_ne c.hq_deg).2
      · exact (hU1_fac 2 c.p c.hp_ne c.hp_deg).2
      · exact (hU1_fac 2 c.q c.hq_ne c.hq_deg).2
      · exact (hU1_fac 1 c.p c.hp_ne c.hp_deg).2
      · exact (hU1_fac 1 c.q c.hq_ne c.hq_deg).2
      · exact hren3_not _ p_t (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
      · exact hren3_not _ q_0 (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
      · exact ⟨hS8_pt.2.1, hS8_pt.2.2.1, hS8_pt.2.2.2.1⟩
      · exact ⟨hS8_q0.2.1, hS8_q0.2.2.1, hS8_q0.2.2.2.1⟩
      · exact hren3_not _ c.p (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
      · exact hren3_not _ p_t (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
      · exact hren3_not _ c.p (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
      · exact hren3_not _ c.q (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
      · exact hren3_not _ c.p (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
      · exact hren3_not _ c.q (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
      · exact hren3_not _ p_t (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hpt_not2)
      · exact hren3_not _ q_0 (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
          (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr (List.prod_ne_zero (fun h0 ↦ hfac1_ne 0 h0 rfl))
    let a : InitialData 4 K := update (update a₀ a04V 0) a01V 0
    have ha04 : a a04V = 0 := by dsimp only [a]; rw [update_of_ne a01V_disjoint_4B.1.symm, update_self]
    have ha01 : a a01V = 0 := update_self a01V 0 _
    have hev_fac1 : ∀ P ∈ facs1, eval a P ≠ 0 := fun P hP ↦ by
      have h0 : eval a₀ P ≠ 0 := fun h ↦ ha₀ (by rw [map_list_prod]; exact List.prod_eq_zero (List.mem_map.mpr ⟨P, hP, h⟩))
      have heq : eval a P = eval a₀ P := eval_eq_of_eq_on_vars fun w hw ↦ by
        dsimp only [a]
        rw [update_of_ne (fun (e : w = a01V) ↦ by subst e; exact (hfac1_not P hP).2.1 hw),
          update_of_ne (fun (e : w = a04V) ↦ by subst e; exact (hfac1_not P hP).1 hw)]
      rwa [heq]
    have hG2a : eval a G2 ≠ 0 := hev_fac1 G2 (by simp [facs1])
    have hG1_sl : polyInVar u5V a G1 ≠ 0 := hG2_ev a hG2a
    have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    have hA2a : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by
      simpa [eval_rename] using hev_fac1 (rename (lowerInitSub 2) (topASub Q)) (by simp [facs1])
    have hA3a : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
      simpa [eval_rename] using hev_fac1 (rename (lowerInitSub 3) (topASub Q)) (by simp [facs1])
    have hAt01_L1 : eval (a ∘ lowerInitSub 1) c.At01 ≠ 0 := by
      simpa [eval_rename] using hev_fac1 (rename (lowerInitSub 1) c.At01) (by simp [facs1])
    have hU1_ext (b : Fin 4) (R : MvPolynomial (Fin 3) K) (hRdeg : ∀ i, R.degreeOf i ≤ 1)
        (hmem : evalZeroVar a04V (numU01 (Q := Q) 1 (rename (v12Tuple b) R)) ∈ facs1) :
        eval (upperProf Q a 1 ∘ v12Tuple b) R ≠ 0 := by
      have h1 := hev_fac1 _ hmem
      have hinj : Injective (v12Tuple b) := fun i j h ↦ congrArg Prod.snd (v12Tuple_injective (a₁ := (b, i)) (a₂ := (b, j)) h)
      have hFdeg : ∀ u, (rename (v12Tuple b) R).degreeOf u ≤ 1 := fun u ↦ by
        by_cases hu : ∃ i : Fin 3, v12Tuple b i = u
        · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective hinj]; exact hRdeg i
        · rw [notMem_vars_iff_degreeOf_eq_zero.mp (fun hm ↦ by
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩)]
          exact Nat.zero_le 1
      have h0 : w3Sub 0 ∉ (rename (v12Tuple b) R).vars := fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact (v12Tuple_ne_excluded b i).2.1 hi
      have h3 : w3Sub 3 ∉ (rename (v12Tuple b) R).vars := fun hm ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact (v12Tuple_ne_excluded b i).2.2 hi
      rw [eval_evalZeroVar, hupd04, eval_numU01 d (Or.inr rfl) hFdeg h0 h3 a hA2a hA3a, eval_rename] at h1
      exact right_ne_zero_of_mul h1
    have hLHS_ne : -(eval (upperProf Q a 1 ∘ tupleM) c.p / eval (upperProf Q a 1 ∘ tupleM) c.q *
          (eval (upperProf Q a 1 ∘ tupleBot) c.p / eval (upperProf Q a 1 ∘ tupleBot) c.q)) /
        (eval (upperProf Q a 1 ∘ tuple0) c.p / eval (upperProf Q a 1 ∘ tuple0) c.q *
          (eval (upperProf Q a 1 ∘ tuple3) c.p / eval (upperProf Q a 1 ∘ tuple3) c.q)) ≠ 0 := by
      refine div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
        (div_ne_zero (by simpa [tupleM_eq_v12_fun] using hU1_ext 3 c.p c.hp_deg (by simp [facs1, tupleM_eq_v12_fun]))
          (by simpa [tupleM_eq_v12_fun] using hU1_ext 3 c.q c.hq_deg (by simp [facs1, tupleM_eq_v12_fun])))
        (div_ne_zero (by simpa [tupleBot_eq_v12_fun] using hU1_ext 0 c.p c.hp_deg (by simp [facs1, tupleBot_eq_v12_fun]))
          (by simpa [tupleBot_eq_v12_fun] using hU1_ext 0 c.q c.hq_deg (by simp [facs1, tupleBot_eq_v12_fun])))))
        (mul_ne_zero
          (div_ne_zero (by simpa [tuple0_eq_v12_fun] using hU1_ext 2 c.p c.hp_deg (by simp [facs1, tuple0_eq_v12_fun]))
            (by simpa [tuple0_eq_v12_fun] using hU1_ext 2 c.q c.hq_deg (by simp [facs1, tuple0_eq_v12_fun])))
          (div_ne_zero (by simpa [tuple3_eq_v12_fun] using hU1_ext 1 c.p c.hp_deg (by simp [facs1, tuple3_eq_v12_fun]))
            (by simpa [tuple3_eq_v12_fun] using hU1_ext 1 c.q c.hq_deg (by simp [facs1, tuple3_eq_v12_fun]))))
    have hqM0_ne : eval (upperProf Q a 2 ∘ tupleM) q_0 ≠ 0 := by
      have h1 := hev_fac1 (numU2_S8 (Q := Q) (rename tupleM q_0)) (by simp [facs1])
      have hle2 : ∀ u ∈ (rename tupleM q_0).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hu)
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
        · left; exact tupleM_0_le2
        · right; decide
        · exact absurd hi hq0_not2
      have hdeg : ∀ u, (rename tupleM q_0).degreeOf u ≤ 1 := fun u ↦ by
        by_cases hu : ∃ i, tupleM i = u
        · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective tupleM_injective]; exact hq0_deg i
        · rw [notMem_vars_iff_degreeOf_eq_zero.mp (fun hm ↦ by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩)]; exact Nat.zero_le 1
      rw [eval_numU2_S8 d hdeg hle2 a hA3a, eval_rename] at h1
      exact right_ne_zero_of_mul h1
    have hp31_ne : eval (a ∘ upperInitMap 2 ∘ tuple3) p_t ≠ 0 := by
      simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (upperInitMap 2 ∘ tuple3) p_t) (by simp [facs1])
    have hpL4M_ne : eval (a ∘ lowerInitSub 4 ∘ tupleM) c.p ≠ 0 := by
      simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (lowerInitSub 4 ∘ tupleM) c.p) (by simp [facs1])
    have hqL43_0 : eval (a ∘ lowerInitSub 4 ∘ tuple3) q_0 ≠ 0 := by
      simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (lowerInitSub 4 ∘ tuple3) q_0) (by simp [facs1])
    -- Build the linear polynomial `P_t : Polynomial K` in `t = u5V`!
    let cLHS : K :=
      (-(eval (upperProf Q a 1 ∘ tupleM) c.p / eval (upperProf Q a 1 ∘ tupleM) c.q *
          (eval (upperProf Q a 1 ∘ tupleBot) c.p / eval (upperProf Q a 1 ∘ tupleBot) c.q)) /
        (eval (upperProf Q a 1 ∘ tuple0) c.p / eval (upperProf Q a 1 ∘ tuple0) c.q *
          (eval (upperProf Q a 1 ∘ tuple3) c.p / eval (upperProf Q a 1 ∘ tuple3) c.q))) *
      (eval (a ∘ lowerInitSub 1) c.At01 * eval (upperProf Q a 2 ∘ tupleM) q_0 *
        eval (a ∘ upperInitMap 2 ∘ tuple3) p_t * eval (a ∘ lowerInitSub 4 ∘ tupleM) c.p)
    let cRHS : K :=
      eval (a ∘ lowerInitSub 1) c.Bstar * eval (upperProf Q a 2 ∘ tupleM) p_t *
        eval (a ∘ upperInitMap 2 ∘ tuple3) q_0 * eval (a ∘ lowerInitSub 4 ∘ tuple3) p_t *
        eval (a ∘ lowerInitSub 4 ∘ tupleM) c.q
    let pQ4 : Polynomial K := Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4 ∘ tuple3) q_0) +
      Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4 ∘ tuple3) (pderiv 2 c.q)) * Polynomial.X
    let P_t : Polynomial K := Polynomial.C cLHS * pQ4 - Polynomial.C cRHS * Polynomial.X
    have hPt_ne : P_t ≠ 0 := fun h0 ↦ by
      have h0' := congrArg (Polynomial.eval 0) h0
      dsimp only [P_t, pQ4, cLHS] at h0'
      simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero, sub_zero] at h0'
      exact mul_ne_zero (mul_ne_zero hLHS_ne (mul_ne_zero (mul_ne_zero (mul_ne_zero hAt01_L1 hqM0_ne) hp31_ne) hpL4M_ne))
        hqL43_0 h0'
    have hpQ4_ne : pQ4 ≠ 0 := fun h0 ↦ hqL43_0 (by
      have := congrArg (Polynomial.eval 0) h0; simpa [pQ4] using this)
    let badT : Finset K := {0} ∪ (polyInVar u5V a G1).roots.toFinset ∪ pQ4.roots.toFinset ∪ P_t.roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
    have ht0 : t ≠ 0 := fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))
    have htG1 : eval (update a u5V t) G1 ≠ 0 := fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG1_sl).mpr (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h))))))
    have htQ4 : eval (a ∘ lowerInitSub 4 ∘ tuple3) q_0 + t * eval (a ∘ lowerInitSub 4 ∘ tuple3) (pderiv 2 c.q) ≠ 0 := fun h ↦
      ht (Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpQ4_ne).mpr (by
          rw [Polynomial.IsRoot.def]; simp only [pQ4, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination h)))))
    let at' : InitialData 4 K := update a u5V t
    have hL4_t3 : at' ∘ lowerInitSub 4 ∘ tuple3 = update (a ∘ lowerInitSub 4 ∘ tuple3) 2 t := by
      funext i; dsimp only [Function.comp_apply, at']
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.2 _ (by decide))]; rfl
      · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2), update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.2 _ (by decide))]; rfl
      · rw [update_self, case4B_lower_coords.2.2.2.2.2.2.2.2.2.2.2.2, update_self]
    have hU2_tB : at' ∘ upperInitMap 2 ∘ tupleBot = update (a ∘ upperInitMap 2 ∘ tupleBot) 2 t := by
      funext i; dsimp only [Function.comp_apply, at']
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2), update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tupleBot_le2 0) (by decide))]; rfl
      · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2), update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tupleBot_le2 1) (by decide))]; rfl
      · rw [update_self, case4B_lower_coords.2.2.2.2.2.2.2.2.2.2.2.1, update_self]
    have hU1_fix_t (r_t : Fin 3 → NonTop4) (hr_t : ∀ i, r_t i ≠ w3Sub 0 ∧ r_t i ≠ w3Sub 3) :
        upperProf Q at' 1 ∘ r_t = upperProf Q a 1 ∘ r_t := by
      funext i; dsimp only [Function.comp_apply]
      by_cases hw : Cube.weight (r_t i).1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 1 (r_t i) hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [at']
        rw [update_of_ne (by rw [← upperInitMap_val_of_le2 1 (r_t i) hw]; exact u5V_disjoint_4B.2.2.2.2.2.2.1 (r_t i) hw)]
      · have hw3 : Cube.weight (r_t i).1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) (r_t i); omega
        rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) (r_t i) hw3 with h | h | h | h
        · exact absurd h (hr_t i).1
        · rw [h, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA,
            show at' ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 by funext u; dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.1 u)]]
        · rw [h, show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA,
            show at' ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 by funext u; dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u)]]
        · exact absurd h (hr_t i).2
    have hL1_fix_t (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) :
        eval (at' ∘ lowerInitSub 1) R = eval (a ∘ lowerInitSub 1) R :=
      eval_eq_of_eq_on_vars fun u hu ↦ by
        dsimp only [Function.comp_apply, at']
        rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 u (fun e ↦ h12 (e ▸ hu))).2]
    have hU2_M_fix_t (R : MvPolynomial (Fin 3) K) (h2 : (2 : Fin 3) ∉ R.vars) :
        eval (upperProf Q at' 2 ∘ tupleM) R = eval (upperProf Q a 2 ∘ tupleM) R := by
      refine eval_eq_of_eq_on_vars fun i hi ↦ ?_
      dsimp only [Function.comp_apply]
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · have hlt := upperInitMap_weight_lt4 2 (tupleM 0) tupleM_0_le2
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        dsimp only [at']
        rw [update_of_ne (by rw [← upperInitMap_val_of_le2 2 (tupleM 0) tupleM_0_le2]; exact u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ tupleM_0_le2 (by decide))]
      · rw [show tupleM 1 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA,
          show at' ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 by funext u; dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u)]]
      · exact absurd hi h2
    have hU2_t3_fix_t : at' ∘ upperInitMap 2 ∘ tuple3 = a ∘ upperInitMap 2 ∘ tuple3 := by
      funext i; dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tuple3_le2 i) (by fin_cases i <;> decide))]
    have hU2_t0_fix_t : at' ∘ upperInitMap 2 ∘ tuple0 = a ∘ upperInitMap 2 ∘ tuple0 := by
      funext i; dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tuple0_le2 i) (by fin_cases i <;> decide))]
    have hL0_t_fix_t (t' : Fin 3 → NonTop4) (ht' : ∀ i, t' i ≠ w12Sub) :
        at' ∘ lowerInitSub 0 ∘ t' = a ∘ lowerInitSub 0 ∘ t' := funext fun i ↦ by
      dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 (t' i) (ht' i)).1]
    have hL4_tM_fix_t : at' ∘ lowerInitSub 4 ∘ tupleM = a ∘ lowerInitSub 4 ∘ tupleM := funext fun i ↦ by
      dsimp only [Function.comp_apply, at']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.2 _ (by fin_cases i <;> decide))]
    have hlim := case4B_limit_a01_z_dvd_p c hpz0 G_Einv hGE_ev at'
      (by dsimp only [at']; rw [update_of_ne u5V_disjoint_4B.1.symm, ha04])
      (by dsimp only [at']; rw [update_of_ne u5V_disjoint_4B.2.1.symm, ha01])
      (hG1_ev at' htG1)
      (by dsimp only [at']; rw [update_of_ne u5V_disjoint_4B.2.2.1.symm]; simpa using hev_fac1 (X a14V) (by simp [facs1]))
      (by dsimp only [at']; rw [update_self]; exact ht0)
      (by rw [hL1_fix_t c.At01 c.hAt01_not.1]; exact hAt01_L1)
      (by rw [hU2_t3_fix_t]; exact hp31_ne)
      (by rw [hU2_M_fix_t q_0 hq0_not2]; exact hqM0_ne)
      (by rw [hU2_t0_fix_t]; simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (upperInitMap 2 ∘ tuple0) c.p) (by simp [facs1]))
      (by
        rw [hU2_tB, hp_fac, map_mul, eval_X, update_self, eval_update_of_notMem hpt_not2]
        exact mul_ne_zero ht0 (by simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (upperInitMap 2 ∘ tupleBot) p_t) (by simp [facs1])))
      (by rw [hL0_t_fix_t tupleM (fun i ↦ (v12Tuple_ne_excluded 3 i).1)]; simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (lowerInitSub 0 ∘ tupleM) c.p) (by simp [facs1]))
      (by rw [hL0_t_fix_t tuple0 (fun i ↦ (v12Tuple_ne_excluded 2 i).1)]; simpa [eval_rename, Function.comp_assoc] using hev_fac1 (rename (lowerInitSub 0 ∘ tuple0) c.q) (by simp [facs1]))
      (by rw [hL4_tM_fix_t]; exact hpL4M_ne)
      (by rw [hL4_t3, eval_update_linear (c.hq_deg 2)]; exact htQ4)
    dsimp only at hlim
    rw [hU1_fix_t tupleM (fun i ↦ ⟨(v12Tuple_ne_excluded 3 i).2.1, (v12Tuple_ne_excluded 3 i).2.2⟩),
      hU1_fix_t tupleBot (fun i ↦ ⟨(v12Tuple_ne_excluded 0 i).2.1, (v12Tuple_ne_excluded 0 i).2.2⟩),
      hU1_fix_t tuple0 (fun i ↦ ⟨(v12Tuple_ne_excluded 2 i).2.1, (v12Tuple_ne_excluded 2 i).2.2⟩),
      hU1_fix_t tuple3 (fun i ↦ ⟨(v12Tuple_ne_excluded 1 i).2.1, (v12Tuple_ne_excluded 1 i).2.2⟩),
      hL1_fix_t c.At01 c.hAt01_not.1, hL1_fix_t c.Bstar c.hBstar_not.1,
      hU2_M_fix_t q_0 hq0_not2, hU2_M_fix_t p_t hpt_not2,
      hU2_t3_fix_t, hL4_tM_fix_t, hL4_t3] at hlim
    have hp4_ev : eval (update (a ∘ lowerInitSub 4 ∘ tuple3) 2 t) c.p = t * eval (a ∘ lowerInitSub 4 ∘ tuple3) p_t := by
      rw [hp_fac, map_mul, eval_X, update_self, eval_update_of_notMem hpt_not2]
    have hq4_ev : eval (update (a ∘ lowerInitSub 4 ∘ tuple3) 2 t) c.q =
        eval (a ∘ lowerInitSub 4 ∘ tuple3) q_0 + t * eval (a ∘ lowerInitSub 4 ∘ tuple3) (pderiv 2 c.q) :=
      eval_update_linear (c.hq_deg 2) _ t
    rw [hp4_ev, hq4_ev] at hlim
    apply ht
    refine Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPt_ne).mpr ?_))
    rw [Polynomial.IsRoot.def]; dsimp only [P_t, pQ4, cLHS, cRHS]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hlim
  · -- **Subcase 2 (`z ∤ p` and `z ∤ q`):** Kill `W_z := q * ∂_2 p - p * ∂_2 q` via `(v01011, u5V)`!
    let Wz : MvPolynomial (Fin 3) K := c.q * pderiv 2 c.p - c.p * pderiv 2 c.q
    by_cases hWz0 : Wz = 0
    · exact notMem_vars_of_isRelPrime_wronskian c.hrel c.hp_deg c.hq_deg hWz0
    · exfalso
      let p_0 : MvPolynomial (Fin 3) K := evalZeroVar 2 c.p
      let q_0 : MvPolynomial (Fin 3) K := evalZeroVar 2 c.q
      have hp0_not2 : (2 : Fin 3) ∉ p_0.vars := notMem_vars_evalZeroVar 2 c.p
      have hq0_not2 : (2 : Fin 3) ∉ q_0.vars := notMem_vars_evalZeroVar 2 c.q
      have hp0_deg : ∀ i : Fin 3, p_0.degreeOf i ≤ 1 := fun i ↦ (degreeOf_evalZeroVar_le 2 i c.p).trans (c.hp_deg i)
      have hq0_deg : ∀ i : Fin 3, q_0.degreeOf i ≤ 1 := fun i ↦ (degreeOf_evalZeroVar_le 2 i c.q).trans (c.hq_deg i)
      have hWz_eq : Wz = q_0 * pderiv 2 c.p - p_0 * pderiv 2 c.q := by
        dsimp only [Wz, p_0, q_0]
        linear_combination pderiv 2 c.p * eq_X_mul_pderiv_add_evalZeroVar (c.hq_deg 2) -
          pderiv 2 c.q * eq_X_mul_pderiv_add_evalZeroVar (c.hp_deg 2)
      have hWz_not2 : (2 : Fin 3) ∉ Wz.vars := by
        rw [hWz_eq]; intro hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim hq0_not2 (notMem_vars_pderiv_of_degreeOf_le_one (c.hp_deg 2))
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim hp0_not2 (notMem_vars_pderiv_of_degreeOf_le_one (c.hq_deg 2))
      obtain ⟨G3, hG3_ne, hG3_v01, hG3_sub, hG3_ev⟩ := exists_slice_guard_ne_zero v01011 hG2_ne
      have hG3_a04 : a04V ∉ G3.vars := fun h ↦ hG2_a04 (hG3_sub h)
      have hG3_a01 : a01V ∉ G3.vars := fun h ↦ hG2_a01 (hG3_sub h)
      have hG3_u5 : u5V ∉ G3.vars := fun h ↦ hG2_u5 (hG3_sub h)
      have hS8_p0 := numU2_S8_tupleM_ne_zero d hpz0 hp0_deg hp0_not2
      have hS8_q0 := numU2_S8_tupleM_ne_zero d hqz0_ne hq0_deg hq0_not2
      let facs2 : List (MvPolynomial (InitialVertex 4) K) := [
        G3, X a14V,
        rename (lowerInitSub 1) c.At01,
        rename (lowerInitSub 3) (topASub Q),
        rename (lowerInitSub 0 ∘ tupleM) Wz,
        rename (lowerInitSub 4 ∘ tuple3) Wz,
        numU2_S8 (Q := Q) (rename tupleM p_0),
        numU2_S8 (Q := Q) (rename tupleM q_0),
        rename (upperInitMap 2 ∘ tuple3) p_0,
        rename (upperInitMap 2 ∘ tuple3) q_0,
        rename (lowerInitSub 0 ∘ tuple0) c.p,
        rename (lowerInitSub 0 ∘ tuple0) c.q,
        rename (lowerInitSub 4 ∘ tupleM) c.p,
        rename (lowerInitSub 4 ∘ tupleM) c.q,
        rename (upperInitMap 2 ∘ tupleBot) p_0,
        rename (upperInitMap 2 ∘ tupleBot) q_0]
      have hinj_U2_t3 : Injective (upperInitMap 2 ∘ tuple3) := fun i j h ↦
        tuple3_injective (upperInitMap_inj_on_le2 2 _ _ (tuple3_le2 i) (tuple3_le2 j) h)
      have hinj_U2_tB : Injective (upperInitMap 2 ∘ tupleBot) := fun i j h ↦
        tupleBot_injective (upperInitMap_inj_on_le2 2 _ _ (tupleBot_le2 i) (tupleBot_le2 j) h)
      have hfac2_ne : ∀ P ∈ facs2, P ≠ 0 := by
        intro P hP
        simp only [facs2, List.mem_cons, List.mem_nil_iff, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hG3_ne
        · exact X_ne_zero _
        · exact fun h0 ↦ c.hAt01_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ hWz0 (rename_injective _ ((lowerInitSub_injective 0).comp tupleM_injective) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ hWz0 (rename_injective _ ((lowerInitSub_injective 4).comp tuple3_injective) (h0.trans (map_zero _).symm))
        · exact hS8_p0.1
        · exact hS8_q0.1
        · exact fun h0 ↦ hpz0 (rename_injective _ hinj_U2_t3 (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ hqz0_ne (rename_injective _ hinj_U2_t3 (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ c.hp_ne (rename_injective _ ((lowerInitSub_injective 0).comp tuple0_injective) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ c.hq_ne (rename_injective _ ((lowerInitSub_injective 0).comp tuple0_injective) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ c.hp_ne (rename_injective _ ((lowerInitSub_injective 4).comp tupleM_injective) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ c.hq_ne (rename_injective _ ((lowerInitSub_injective 4).comp tupleM_injective) (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ hpz0 (rename_injective _ hinj_U2_tB (h0.trans (map_zero _).symm))
        · exact fun h0 ↦ hqz0_ne (rename_injective _ hinj_U2_tB (h0.trans (map_zero _).symm))
      have hfac2_not : ∀ P ∈ facs2, a04V ∉ P.vars ∧ a01V ∉ P.vars ∧ u5V ∉ P.vars ∧ v01011 ∉ P.vars := by
        intro P hP
        have hren3 (f : Fin 3 → InitialVertex 4) (R : MvPolynomial (Fin 3) K)
            (h0 : ∀ i ∈ R.vars, f i ≠ a04V) (h1 : ∀ i ∈ R.vars, f i ≠ a01V)
            (h2 : ∀ i ∈ R.vars, f i ≠ u5V) (h3 : ∀ i ∈ R.vars, f i ≠ v01011) :
            a04V ∉ (rename f R).vars ∧ a01V ∉ (rename f R).vars ∧ u5V ∉ (rename f R).vars ∧ v01011 ∉ (rename f R).vars := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
          · intro hm; obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm)
            first | exact h0 i hi heq | exact h1 i hi heq | exact h2 i hi heq | exact h3 i hi heq
        simp only [facs2, List.mem_cons, List.mem_nil_iff, or_false] at hP
        rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hG3_a04, hG3_a01, hG3_u5, hG3_v01⟩
        · simp [MvPolynomial.vars_X, (by decide : a04V ≠ a14V), (by decide : a01V ≠ a14V),
            (by decide : u5V ≠ a14V), (by decide : v01011 ≠ a14V)]
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro hm; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm))
          · exact a04_not_L123 1 (Or.inl rfl) u heq
          · exact (a01V_disjoint_4B.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hAt01_not.2.1 (e ▸ hu))).2 heq
          · exact (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hAt01_not.1 (e ▸ hu))).2 heq
          · exact (by decide : ∀ u : NonTop4, lowerInitSub 1 u ≠ v01011) u heq
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro hm; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm))
          · exact a04_not_L123 3 (Or.inr (Or.inr rfl)) u heq
          · exact (a01V_disjoint_4B.2.2.2.2.2.2.2.1 u).2.1 heq
          · exact u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u heq
          · exact v01011_disjoint.2.2.2.2.2.2.1 u heq
        · exact hren3 _ Wz (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
        · exact hren3 _ Wz (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hWz_not2)
        · exact hS8_p0.2
        · exact hS8_q0.2
        · exact hren3 _ p_0 (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
        · exact hren3 _ q_0 (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
        · exact hren3 _ c.p (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
            (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
        · exact hren3 _ c.q (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
            (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
        · exact hren3 _ c.p (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
            (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
        · exact hren3 _ c.q (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
            (fun i _ ↦ by fin_cases i <;> decide) (fun i _ ↦ by fin_cases i <;> decide)
        · exact hren3 _ p_0 (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hp0_not2)
        · exact hren3 _ q_0 (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
            (fun i hi ↦ by fin_cases i <;> first | decide | exact absurd hi hq0_not2)
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr (List.prod_ne_zero (fun h0 ↦ hfac2_ne 0 h0 rfl))
      let a : InitialData 4 K := update (update a₀ a04V 0) a01V 0
      have ha04 : a a04V = 0 := by dsimp only [a]; rw [update_of_ne a01V_disjoint_4B.1.symm, update_self]
      have ha01 : a a01V = 0 := update_self a01V 0 _
      have hev_fac2 : ∀ P ∈ facs2, eval a P ≠ 0 := fun P hP ↦ by
        have h0 : eval a₀ P ≠ 0 := fun h ↦ ha₀ (by rw [map_list_prod]; exact List.prod_eq_zero (List.mem_map.mpr ⟨P, hP, h⟩))
        have heq : eval a P = eval a₀ P := eval_eq_of_eq_on_vars fun w hw ↦ by
          dsimp only [a]
          rw [update_of_ne (fun (e : w = a01V) ↦ by subst e; exact (hfac2_not P hP).2.1 hw),
            update_of_ne (fun (e : w = a04V) ↦ by subst e; exact (hfac2_not P hP).1 hw)]
        rwa [heq]
      have hG2_sl : polyInVar v01011 a G2 ≠ 0 := hG3_ev a (hev_fac2 G3 (by simp [facs2]))
      have hWz_L0 : eval (a ∘ lowerInitSub 0 ∘ tupleM) Wz ≠ 0 := by
        simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (lowerInitSub 0 ∘ tupleM) Wz) (by simp [facs2])
      have hWz_L4 : eval (a ∘ lowerInitSub 4 ∘ tuple3) Wz ≠ 0 := by
        simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (lowerInitSub 4 ∘ tuple3) Wz) (by simp [facs2])
      -- Pick TWO good `s₁, s₂` for `v01011` with `F_0(s₁) ≠ F_0(s₂)`!
      obtain ⟨s₁, s₂, hs1_b, hs2_b, hp0_s1, hq0_s1, hp0_s2, hq0_s2, hF0_ne⟩ :=
        exists_two_distinct_mobius_vals 2 (c.hp_deg 2) (c.hq_deg 2) (a ∘ lowerInitSub 0 ∘ tupleM)
          hWz_L0 (polyInVar v01011 a G2).roots.toFinset
      have hG1_s (s : K) (hs : s ∉ (polyInVar v01011 a G2).roots.toFinset) :
          polyInVar u5V (update a v01011 s) G1 ≠ 0 :=
        hG2_ev (update a v01011 s) (fun h ↦ hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG2_sl).mpr
          (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h))))
      have hG1_s1 := hG1_s s₁ hs1_b
      have hG1_s2 := hG1_s s₂ hs2_b
      -- Pick TWO good `t₁, t₂` for `u5V` with `F_2(t₁) ≠ F_2(t₂)`!
      let vB2 : Fin 3 → K := a ∘ upperInitMap 2 ∘ tupleBot
      have hpB_ne : polyInVar 2 vB2 c.p ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (Polynomial.eval 0) h0
        rw [Polynomial.eval_zero, eval_polyInVar, ← eval_evalZeroVar] at h1
        have hne : eval vB2 p_0 ≠ 0 := by
          simpa [vB2, eval_rename, Function.comp_assoc] using hev_fac2 (rename (upperInitMap 2 ∘ tupleBot) p_0) (by simp [facs2])
        exact hne h1
      have hqB_ne : polyInVar 2 vB2 c.q ≠ 0 := fun h0 ↦ by
        have h1 := congrArg (Polynomial.eval 0) h0
        rw [Polynomial.eval_zero, eval_polyInVar, ← eval_evalZeroVar] at h1
        have hne : eval vB2 q_0 ≠ 0 := by
          simpa [vB2, eval_rename, Function.comp_assoc] using hev_fac2 (rename (upperInitMap 2 ∘ tupleBot) q_0) (by simp [facs2])
        exact hne h1
      let badT : Finset K := {0} ∪
        (polyInVar u5V (update a v01011 s₁) G1).roots.toFinset ∪
        (polyInVar u5V (update a v01011 s₂) G1).roots.toFinset ∪
        (polyInVar 2 vB2 c.p).roots.toFinset ∪
        (polyInVar 2 vB2 c.q).roots.toFinset
      obtain ⟨t₁, t₂, ht1_b, ht2_b, hp2_t1, hq2_t1, hp2_t2, hq2_t2, hF2_ne⟩ :=
        exists_two_distinct_mobius_vals 2 (c.hp_deg 2) (c.hq_deg 2) (a ∘ lowerInitSub 4 ∘ tuple3) hWz_L4 badT
      -- Extract the 4-point scalar equations for `(s, t) ∈ {s₁, s₂} × {t₁, t₂}`!
      let fval : (Fin 3 → K) → K := fun v ↦ eval v c.p / eval v c.q
      let fM2_0 : K := eval (upperProf Q a 2 ∘ tupleM) p_0 / eval (upperProf Q a 2 ∘ tupleM) q_0
      let f32_0 : K := eval (a ∘ upperInitMap 2 ∘ tuple3) p_0 / eval (a ∘ upperInitMap 2 ∘ tuple3) q_0
      let F0 (s : K) : K := fval (update (a ∘ lowerInitSub 0 ∘ tupleM) 2 s)
      let F1 (t : K) : K := fval (update vB2 2 t)
      let F2 (t : K) : K := fval (update (a ∘ lowerInitSub 4 ∘ tuple3) 2 t)
      let A2 : K := -(fM2_0 / f32_0) / fval (a ∘ lowerInitSub 4 ∘ tupleM)
      let A3 : K := fM2_0 * fval (a ∘ lowerInitSub 0 ∘ tuple0) / fval (a ∘ lowerInitSub 4 ∘ tupleM)
      have hA3a : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
        simpa [eval_rename] using hev_fac2 (rename (lowerInitSub 3) (topASub Q)) (by simp [facs2])
      have hpM0_ne : eval (upperProf Q a 2 ∘ tupleM) p_0 ≠ 0 := by
        have h1 := hev_fac2 (numU2_S8 (Q := Q) (rename tupleM p_0)) (by simp [facs2])
        have hle2 : ∀ u ∈ (rename tupleM p_0).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hu)
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · left; exact tupleM_0_le2
          · right; decide
          · exact absurd hi hp0_not2
        have hdeg : ∀ u, (rename tupleM p_0).degreeOf u ≤ 1 := fun u ↦ by
          by_cases hu : ∃ i, tupleM i = u
          · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective tupleM_injective]; exact hp0_deg i
          · rw [notMem_vars_iff_degreeOf_eq_zero.mp (fun hm ↦ by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩)]; exact Nat.zero_le 1
        rw [eval_numU2_S8 d hdeg hle2 a hA3a, eval_rename] at h1; exact right_ne_zero_of_mul h1
      have hqM0_ne : eval (upperProf Q a 2 ∘ tupleM) q_0 ≠ 0 := by
        have h1 := hev_fac2 (numU2_S8 (Q := Q) (rename tupleM q_0)) (by simp [facs2])
        have hle2 : ∀ u ∈ (rename tupleM q_0).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hu)
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · left; exact tupleM_0_le2
          · right; decide
          · exact absurd hi hq0_not2
        have hdeg : ∀ u, (rename tupleM q_0).degreeOf u ≤ 1 := fun u ↦ by
          by_cases hu : ∃ i, tupleM i = u
          · obtain ⟨i, rfl⟩ := hu; rw [degreeOf_rename_of_injective tupleM_injective]; exact hq0_deg i
          · rw [notMem_vars_iff_degreeOf_eq_zero.mp (fun hm ↦ by obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hm); exact hu ⟨i, hi⟩)]; exact Nat.zero_le 1
        rw [eval_numU2_S8 d hdeg hle2 a hA3a, eval_rename] at h1; exact right_ne_zero_of_mul h1
      have hp30_ne : eval (a ∘ upperInitMap 2 ∘ tuple3) p_0 ≠ 0 := by
        simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (upperInitMap 2 ∘ tuple3) p_0) (by simp [facs2])
      have hq30_ne : eval (a ∘ upperInitMap 2 ∘ tuple3) q_0 ≠ 0 := by
        simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (upperInitMap 2 ∘ tuple3) q_0) (by simp [facs2])
      have hfM2_ne : fM2_0 ≠ 0 := div_ne_zero hpM0_ne hqM0_ne
      have hf32_ne : f32_0 ≠ 0 := div_ne_zero hp30_ne hq30_ne
      have hfL0_ne : fval (a ∘ lowerInitSub 0 ∘ tuple0) ≠ 0 := div_ne_zero
        (by simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (lowerInitSub 0 ∘ tuple0) c.p) (by simp [facs2]))
        (by simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (lowerInitSub 0 ∘ tuple0) c.q) (by simp [facs2]))
      have hfL4_ne : fval (a ∘ lowerInitSub 4 ∘ tupleM) ≠ 0 := div_ne_zero
        (by simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (lowerInitSub 4 ∘ tupleM) c.p) (by simp [facs2]))
        (by simpa [eval_rename, Function.comp_assoc] using hev_fac2 (rename (lowerInitSub 4 ∘ tupleM) c.q) (by simp [facs2]))
      have hA2_ne : A2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (div_ne_zero hfM2_ne hf32_ne)) hfL4_ne
      have hA3_ne : A3 ≠ 0 := div_ne_zero (mul_ne_zero hfM2_ne hfL0_ne) hfL4_ne
      -- Derive the exact `(s, t)` identity at any good `(s, t)`!
      have hpt_eq (s t : K) (hs_g1 : polyInVar u5V (update a v01011 s) G1 ≠ 0)
          (ht_g1 : eval (update (update a v01011 s) u5V t) G1 ≠ 0) (ht0 : t ≠ 0) :
          -(fval (upperProf Q (update a v01011 s) 1 ∘ tupleM) *
              fval (upperProf Q (update a v01011 s) 1 ∘ tupleBot)) /
            (fval (upperProf Q (update a v01011 s) 1 ∘ tuple0) *
              fval (upperProf Q (update a v01011 s) 1 ∘ tuple3)) -
          fM2_0 / fval (a ∘ upperInitMap 2 ∘ tuple0) * (-fval (a ∘ lowerInitSub 0 ∘ tuple0) / F0 s) =
          A2 * F2 t + (A3 / F0 s) * (F2 t / F1 t) := by
        let ast : InitialData 4 K := update (update a v01011 s) u5V t
        let as' : InitialData 4 K := update a v01011 s
        have hU1_fix_t (r_t : Fin 3 → NonTop4) (hr_t : ∀ i, r_t i ≠ w3Sub 0 ∧ r_t i ≠ w3Sub 3) :
            upperProf Q ast 1 ∘ r_t = upperProf Q as' 1 ∘ r_t := by
          funext i; dsimp only [Function.comp_apply]
          by_cases hw : Cube.weight (r_t i).1 ≤ 2
          · have hlt := upperInitMap_weight_lt4 1 (r_t i) hw
            rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
            dsimp only [ast, as']
            rw [update_of_ne (by rw [← upperInitMap_val_of_le2 1 (r_t i) hw]; exact u5V_disjoint_4B.2.2.2.2.2.2.1 (r_t i) hw)]
          · have hw3 : Cube.weight (r_t i).1 = 3 := by
              have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) (r_t i); omega
            rcases (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
              v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) (r_t i) hw3 with h | h | h | h
            · exact absurd h (hr_t i).1
            · rw [h, show w3Sub 1 = upSlot 1 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA,
                show ast ∘ lowerInitSub 2 = as' ∘ lowerInitSub 2 by funext u; dsimp only [Function.comp_apply, ast, as']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.1 u)]]
            · rw [h, show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
                lowerZ_id_eq hMA, lowerZ_id_eq hMA,
                show ast ∘ lowerInitSub 3 = as' ∘ lowerInitSub 3 by funext u; dsimp only [Function.comp_apply, ast, as']; rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u)]]
            · exact absurd h (hr_t i).2
        have hU2_M_fix (R : MvPolynomial (Fin 3) K) (h2 : (2 : Fin 3) ∉ R.vars) :
            eval (upperProf Q ast 2 ∘ tupleM) R = eval (upperProf Q a 2 ∘ tupleM) R := by
          refine eval_eq_of_eq_on_vars fun i hi ↦ ?_
          dsimp only [Function.comp_apply]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · have hlt := upperInitMap_weight_lt4 2 (tupleM 0) tupleM_0_le2
            rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
            dsimp only [ast]
            rw [update_of_ne (by rw [← upperInitMap_val_of_le2 2 (tupleM 0) tupleM_0_le2]; exact u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ tupleM_0_le2 (by decide)),
              update_of_ne (by rw [← upperInitMap_val_of_le2 2 (tupleM 0) tupleM_0_le2]; exact v01011_disjoint.2.2.2.2.2.1 _ tupleM_0_le2)]
          · rw [show tupleM 1 = upSlot 2 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
              lowerZ_id_eq hMA, lowerZ_id_eq hMA,
              show ast ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 by
                funext u; dsimp only [Function.comp_apply, ast]
                rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.1 u), update_of_ne (v01011_disjoint.2.2.2.2.2.2.1 u)]]
          · exact absurd hi h2
        have hU2_t3_fix : ast ∘ upperInitMap 2 ∘ tuple3 = a ∘ upperInitMap 2 ∘ tuple3 := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast]
          rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tuple3_le2 i) (by fin_cases i <;> decide)),
            update_of_ne (v01011_disjoint.2.2.2.2.2.1 _ (tuple3_le2 i))]
        have hU2_t0_fix : ast ∘ upperInitMap 2 ∘ tuple0 = a ∘ upperInitMap 2 ∘ tuple0 := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast]
          rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tuple0_le2 i) (by fin_cases i <;> decide)),
            update_of_ne (v01011_disjoint.2.2.2.2.2.1 _ (tuple0_le2 i))]
        have hU2_tB_eq : ast ∘ upperInitMap 2 ∘ tupleBot = update vB2 2 t := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast, vB2]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2),
              update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tupleBot_le2 0) (by decide)),
              update_of_ne (v01011_disjoint.2.2.2.2.2.1 _ (tupleBot_le2 0))]; rfl
          · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.1 _ (tupleBot_le2 1) (by decide)),
              update_of_ne (v01011_disjoint.2.2.2.2.2.1 _ (tupleBot_le2 1))]; rfl
          · rw [update_self, case4B_lower_coords.2.2.2.2.2.2.2.2.2.2.2.1, update_self]
        have hL0_t0_fix : ast ∘ lowerInitSub 0 ∘ tuple0 = a ∘ lowerInitSub 0 ∘ tuple0 := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast]
          rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 (tuple0 i) (by rw [tuple0_eq_v12]; exact (v12Tuple_ne_excluded 2 i).1)).1,
            update_of_ne (v01011_disjoint.2.2.2.2.2.2.2.2.1 i)]
        have hL0_tM_eq : ast ∘ lowerInitSub 0 ∘ tupleM = update (a ∘ lowerInitSub 0 ∘ tupleM) 2 s := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2),
              update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 (tupleM 0) (by rw [tupleM_eq_v12]; exact (v12Tuple_ne_excluded 3 0).1)).1,
              update_of_ne v01011_disjoint.2.2.2.2.2.2.2.2.2.1]; rfl
          · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 (tupleM 1) (by rw [tupleM_eq_v12]; exact (v12Tuple_ne_excluded 3 1).1)).1,
              update_of_ne v01011_disjoint.2.2.2.2.2.2.2.2.2.2]; rfl
          · rw [update_self, show lowerInitSub 0 (tupleM 2) = v01011 from rfl,
              update_of_ne u5V_disjoint_4B.2.2.2.2.2.1.symm, update_self]
        have hL4_tM_fix : ast ∘ lowerInitSub 4 ∘ tupleM = a ∘ lowerInitSub 4 ∘ tupleM := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast]
          rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.2 _ (by fin_cases i <;> decide)),
            update_of_ne (v01011_disjoint.2.2.2.2.2.2.2.1 _)]
        have hL4_t3_eq : ast ∘ lowerInitSub 4 ∘ tuple3 = update (a ∘ lowerInitSub 4 ∘ tuple3) 2 t := funext fun i ↦ by
          dsimp only [Function.comp_apply, ast]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · rw [update_of_ne (by decide : (0 : Fin 3) ≠ 2),
              update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.2 _ (by decide)),
              update_of_ne (v01011_disjoint.2.2.2.2.2.2.2.1 _)]; rfl
          · rw [update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.2.2 _ (by decide)),
              update_of_ne (v01011_disjoint.2.2.2.2.2.2.2.1 _)]; rfl
          · rw [update_self, case4B_lower_coords.2.2.2.2.2.2.2.2.2.2.2.2, update_self]
        have hAt01_L1_st : eval (ast ∘ lowerInitSub 1) c.At01 ≠ 0 := by
          have heq : eval (ast ∘ lowerInitSub 1) c.At01 = eval (a ∘ lowerInitSub 1) c.At01 :=
            eval_eq_of_eq_on_vars fun u hu ↦ by
              dsimp only [Function.comp_apply, ast]
              rw [update_of_ne (u5V_disjoint_4B.2.2.2.2.2.2.2.2.2.1 u (fun e ↦ c.hAt01_not.1 (e ▸ hu))).2,
                update_of_ne ((by decide : ∀ u : NonTop4, lowerInitSub 1 u ≠ v01011) u)]
          rw [heq]; simpa [eval_rename] using hev_fac2 (rename (lowerInitSub 1) c.At01) (by simp [facs2])
        have hlim := case4B_limit_a01_z_not_dvd_p c G_Einv hGE_ev ast
          (by dsimp only [ast]; rw [update_of_ne u5V_disjoint_4B.1.symm, update_of_ne v01011_disjoint.1.symm, ha04])
          (by dsimp only [ast]; rw [update_of_ne u5V_disjoint_4B.2.1.symm, update_of_ne v01011_disjoint.2.1.symm, ha01])
          (hG1_ev ast ht_g1)
          (by dsimp only [ast]; rw [update_of_ne u5V_disjoint_4B.2.2.1.symm, update_of_ne v01011_disjoint.2.2.1.symm]; simpa using hev_fac2 (X a14V) (by simp [facs2]))
          (by dsimp only [ast]; rw [update_self]; exact ht0)
          hAt01_L1_st
          (by rw [hU2_t3_fix]; exact hp30_ne)
          (by rw [hU2_M_fix q_0 hq0_not2]; exact hqM0_ne)
        dsimp only at hlim
        rw [hU1_fix_t tupleM (fun i ↦ ⟨(v12Tuple_ne_excluded 3 i).2.1, (v12Tuple_ne_excluded 3 i).2.2⟩),
          hU1_fix_t tupleBot (fun i ↦ ⟨(v12Tuple_ne_excluded 0 i).2.1, (v12Tuple_ne_excluded 0 i).2.2⟩),
          hU1_fix_t tuple0 (fun i ↦ ⟨(v12Tuple_ne_excluded 2 i).2.1, (v12Tuple_ne_excluded 2 i).2.2⟩),
          hU1_fix_t tuple3 (fun i ↦ ⟨(v12Tuple_ne_excluded 1 i).2.1, (v12Tuple_ne_excluded 1 i).2.2⟩),
          hU2_M_fix p_0 hp0_not2, hU2_M_fix q_0 hq0_not2,
          hU2_t3_fix, hU2_t0_fix, hU2_tB_eq, hL0_t0_fix, hL0_tM_eq, hL4_tM_fix, hL4_t3_eq] at hlim
        dsimp only [A2, A3, F0, F1, F2, fM2_0, f32_0, fval]
        linear_combination hlim
      have ht_ok (t : K) (ht : t ∉ badT) :
          t ≠ 0 ∧ eval (update (update a v01011 s₁) u5V t) G1 ≠ 0 ∧
          eval (update (update a v01011 s₂) u5V t) G1 ≠ 0 := by
        refine ⟨fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h))))),
          fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG1_s1).mpr (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h))))))),
          fun h ↦ ht (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG1_s2).mpr (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h))))))⟩
      obtain ⟨ht1_0, ht1_s1, ht1_s2⟩ := ht_ok t₁ ht1_b
      obtain ⟨ht2_0, ht2_s1, ht2_s2⟩ := ht_ok t₂ ht2_b
      have h11 := hpt_eq s₁ t₁ hG1_s1 ht1_s1 ht1_0
      have h12 := hpt_eq s₁ t₂ hG1_s1 ht2_s1 ht2_0
      have h21 := hpt_eq s₂ t₁ hG1_s2 ht1_s2 ht1_0
      have h22 := hpt_eq s₂ t₂ hG1_s2 ht2_s2 ht2_0
      have halg_d (L a2 a3 f0 t1 t2 r1 r2 : K)
          (h1 : L = a2 * t1 + (a3 / f0) * r1) (h2 : L = a2 * t2 + (a3 / f0) * r2) :
          a2 * (t1 - t2) + (a3 / f0) * (r1 - r2) = 0 := by linear_combination h2 - h1
      have hd1 : A2 * (F2 t₁ - F2 t₂) + (A3 / F0 s₁) * (F2 t₁ / F1 t₁ - F2 t₂ / F1 t₂) = 0 :=
        halg_d _ _ _ _ _ _ _ _ h11 h12
      have hd2 : A2 * (F2 t₁ - F2 t₂) + (A3 / F0 s₂) * (F2 t₁ / F1 t₁ - F2 t₂ / F1 t₂) = 0 :=
        halg_d _ _ _ _ _ _ _ _ h21 h22
      have hdiff : A3 * (1 / F0 s₁ - 1 / F0 s₂) * (F2 t₁ / F1 t₁ - F2 t₂ / F1 t₂) = 0 := by
        have h := sub_eq_zero.mpr (hd1.trans hd2.symm)
        have halg (u v w1 w2 z : K) (he : u + v / w1 * z - (u + v / w2 * z) = 0) :
            v * (1 / w1 - 1 / w2) * z = 0 := by linear_combination he
        exact halg _ _ _ _ _ h
      have hF0s1_ne : F0 s₁ ≠ 0 := div_ne_zero hp0_s1 hq0_s1
      have hF0s2_ne : F0 s₂ ≠ 0 := div_ne_zero hp0_s2 hq0_s2
      have hinv_ne : 1 / F0 s₁ - 1 / F0 s₂ ≠ 0 := fun h0 ↦ hF0_ne (by
        have h1 : 1 / F0 s₁ = 1 / F0 s₂ := sub_eq_zero.mp h0
        have h2 := congrArg (· * (F0 s₁ * F0 s₂)) h1
        field_simp [hF0s1_ne, hF0s2_ne] at h2; exact h2.symm)
      have hratio0 : F2 t₁ / F1 t₁ - F2 t₂ / F1 t₂ = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hA3_ne hinv_ne)
      rw [hratio0, mul_zero, add_zero] at hd1
      exact hF2_ne (sub_eq_zero.mp ((mul_eq_zero.mp hd1).resolve_left hA2_ne))

/-- **Step 2.2 (`y`-Independence of `f = p/q`):** Apply `case4B_indep_z` to `c.rev`! -/
theorem case4B_indep_y [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q) :
    (1 : Fin 3) ∉ c.p.vars ∧ (1 : Fin 3) ∉ c.q.vars := by
  have hrev := case4B_indep_z c.rev
  have hmem (R : MvPolynomial (Fin 3) K) (hnot : (2 : Fin 3) ∉ (rename sw3 R).vars) : (1 : Fin 3) ∉ R.vars := by
    rw [notMem_vars_iff_degreeOf_eq_zero] at hnot ⊢
    have h12 : sw3 1 = 2 := by decide
    rwa [← h12, degreeOf_rename_of_injective sw3_injective] at hnot
  exact ⟨hmem c.p hrev.1, hmem c.q hrev.2⟩

/-- **Complete Elimination of Subcase 4B-2, `f` Non-Constant (`false_of_case4B_nonconst`):**
Under `Case4BData Q`, if `f = p/q` is non-constant (`c.p.vars ≠ ∅ ∨ c.q.vars ≠ ∅`), then `False`! -/
theorem false_of_case4B_nonconst [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (c : Case4BData Q)
    (hnc : ¬ ∃ lam : K, c.p = C lam * c.q) : False := by
  letI : DecidableEq K := Classical.decEq K
  let d : TopB0Data Q := c.toTopB0Data
  have hz := case4B_indep_z c
  have hy := case4B_indep_y c
  have hC_of_vars (P : MvPolynomial (Fin 3) K) (h : P.vars = ∅) : P = C (eval 0 P) := by
    have htd : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ by
      rw [Finsupp.sum, Finset.sum_eq_zero]; intro i hi
      exfalso; have : i ∈ P.vars := (MvPolynomial.mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩
      rw [h] at this; exact Finset.notMem_empty i this)
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hev := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) hC
    rw [eval_C] at hev; rwa [← hev] at hC
  -- Since `1, 2 ∉ p.vars, q.vars`, both `p` and `q` depend ONLY on variable `0`!
  let Wx : MvPolynomial (Fin 3) K := c.q * pderiv 0 c.p - c.p * pderiv 0 c.q
  have hWx_ne : Wx ≠ 0 := by
    intro h0
    have hx := notMem_vars_of_isRelPrime_wronskian c.hrel c.hp_deg c.hq_deg h0
    have hp_emp : c.p.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hx.1 hi
      · exact hy.1 hi
      · exact hz.1 hi
    have hq_emp : c.q.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hx.2 hi
      · exact hy.2 hi
      · exact hz.2 hi
    have hpC : c.p = C (eval 0 c.p) := hC_of_vars c.p hp_emp
    have hqC : c.q = C (eval 0 c.q) := hC_of_vars c.q hq_emp
    have hq0_ne : eval (0 : Fin 3 → K) c.q ≠ 0 := fun h ↦ c.hq_ne (by rw [hqC, h, map_zero])
    exact hnc ⟨eval 0 c.p / eval 0 c.q, by
      conv_lhs => rw [hpC]
      conv_rhs => arg 2; rw [hqC]
      rw [← map_mul, div_mul_cancel₀ _ hq0_ne]⟩
  -- Since `Wx` has no `0, 1, 2` in its vars, `Wx` is a NONZERO CONSTANT `C w0`!
  have hWx_not0 : (0 : Fin 3) ∉ Wx.vars := by
    have h1 : Wx = evalZeroVar 0 c.q * pderiv 0 c.p - evalZeroVar 0 c.p * pderiv 0 c.q := by
      dsimp only [Wx]
      linear_combination pderiv 0 c.p * eq_X_mul_pderiv_add_evalZeroVar (c.hq_deg 0) -
        pderiv 0 c.q * eq_X_mul_pderiv_add_evalZeroVar (c.hp_deg 0)
    rw [h1]; intro hm
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with ha | hb
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim (notMem_vars_evalZeroVar 0 _) (notMem_vars_pderiv_of_degreeOf_le_one (c.hp_deg 0))
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim (notMem_vars_evalZeroVar 0 _) (notMem_vars_pderiv_of_degreeOf_le_one (c.hq_deg 0))
  have hWx_not1 : (1 : Fin 3) ∉ Wx.vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with ha | hb
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hy.2 (fun h ↦ hy.1 (vars_pderiv_sub _ _ h))
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hy.1 (fun h ↦ hy.2 (vars_pderiv_sub _ _ h))
  have hWx_not2 : (2 : Fin 3) ∉ Wx.vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with ha | hb
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha)).elim hz.2 (fun h ↦ hz.1 (vars_pderiv_sub _ _ h))
    · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hb)).elim hz.1 (fun h ↦ hz.2 (vars_pderiv_sub _ _ h))
  have hWx_const (v : Fin 3 → K) : eval v Wx ≠ 0 := by
    have hemp : Wx.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · exact hWx_not0 hi
      · exact hWx_not1 hi
      · exact hWx_not2 hi
    have hC := hC_of_vars Wx hemp
    rw [hC, eval_C]
    exact fun h ↦ hWx_ne (by rw [hC, h, map_zero])
  -- Helper: `eval v c.p` and `eval v c.q` depend ONLY on `v 0`!
  let F1 (x : K) : K := eval ![x, 0, 0] c.p / eval ![x, 0, 0] c.q
  have hev_p_0 (v : Fin 3 → K) : eval v c.p = eval ![v 0, 0, 0] c.p :=
    eval_eq_of_eq_on_vars fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact absurd hi hy.1
      · exact absurd hi hz.1
  have hev_q_0 (v : Fin 3 → K) : eval v c.q = eval ![v 0, 0, 0] c.q :=
    eval_eq_of_eq_on_vars fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact absurd hi hy.2
      · exact absurd hi hz.2
  have hfval_0 (v : Fin 3 → K) : eval v c.p / eval v c.q = F1 (v 0) := by
    dsimp only [F1]; rw [hev_p_0, hev_q_0]
  -- Define the 4 pairwise distinct initial vertices `(xA, xB, xC, xD)`:
  let xA : InitialVertex 4 := upperInitMap 2 (tuple3 0)
  let xB : InitialVertex 4 := upperInitMap 2 (tupleBot 0)
  let xC : InitialVertex 4 := lowerInitSub 0 (tuple0 0)
  let xD : InitialVertex 4 := lowerInitSub 0 (tupleM 0)
  have h4_disj : xB ≠ xA ∧ xB ≠ xC ∧ xB ≠ xD ∧ xB ≠ a04V ∧ xB ≠ v00010 := by decide
  obtain ⟨G_Einv, hGE_ne, hGE_a04, hGE_ev⟩ := exists_case4B_Einv_guard c
  obtain ⟨G1, hG1_ne, hG1_v00, hG1_sub, hG1_ev⟩ := exists_slice_guard_ne_zero v00010 hGE_ne
  have hG1_a04 : a04V ∉ G1.vars := fun h ↦ hGE_a04 (hG1_sub h)
  obtain ⟨G2, hG2_ne, hG2_xB, hG2_sub, hG2_ev⟩ := exists_slice_guard_ne_zero xB hG1_ne
  have hG2_a04 : a04V ∉ G2.vars := fun h ↦ hG1_a04 (hG2_sub h)
  have hG2_v00 : v00010 ∉ G2.vars := fun h ↦ hG1_v00 (hG2_sub h)
  -- Pick ONE `a` with `a a04V = 0` where `eval a G2 ≠ 0` and `F1` is nonzero & well-defined at `xA, xC, xD, U₂'(T_M)[0], L₄'(T_M)[0]`!
  let xM2 : InitialVertex 4 := upperInitMap 2 (tupleM 0)
  let xM4 : InitialVertex 4 := lowerInitSub 4 (tupleM 0)
  have hxM_disj : xM2 ≠ a04V ∧ xM2 ≠ v00010 ∧ xM2 ≠ xB ∧ xM4 ≠ a04V ∧ xM4 ≠ v00010 ∧ xM4 ≠ xB ∧
      xA ≠ a04V ∧ xA ≠ v00010 ∧ xC ≠ a04V ∧ xC ≠ v00010 ∧ xD ≠ a04V ∧ xD ≠ v00010 := by decide
  let ren1 (w : InitialVertex 4) (R : MvPolynomial (Fin 3) K) : MvPolynomial (InitialVertex 4) K :=
    rename (fun _ : Fin 3 ↦ w) R
  have hev_ren1 (w : InitialVertex 4) (R : MvPolynomial (Fin 3) K) (h1 : (1 : Fin 3) ∉ R.vars) (h2 : (2 : Fin 3) ∉ R.vars)
      (a : InitialData 4 K) : eval a (ren1 w R) = eval ![a w, 0, 0] R := by
    dsimp only [ren1]; rw [eval_rename]
    exact eval_eq_of_eq_on_vars fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact absurd hi h1
      · exact absurd hi h2
  have hren1_ne (w : InitialVertex 4) (R : MvPolynomial (Fin 3) K) (hR : R ≠ 0)
      (h1 : (1 : Fin 3) ∉ R.vars) (h2 : (2 : Fin 3) ∉ R.vars) : ren1 w R ≠ 0 := by
    intro h0; obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hR
    have hev := congrArg (MvPolynomial.eval (fun _ : InitialVertex 4 ↦ v 0)) h0
    rw [map_zero, hev_ren1 w R h1 h2] at hev
    have hv_eq : eval v R = eval ![v 0, 0, 0] R := eval_eq_of_eq_on_vars fun i hi ↦ by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · rfl
      · exact absurd hi h1
      · exact absurd hi h2
    exact hv (hv_eq.trans hev)
  have hren1_not (w v : InitialVertex 4) (hwv : w ≠ v) (R : MvPolynomial (Fin 3) K) :
      v ∉ (ren1 w R).vars := fun h ↦ by
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h); exact hwv heq
  let facs3 : List (MvPolynomial (InitialVertex 4) K) := [
    G2, ren1 xA c.p, ren1 xA c.q, ren1 xC c.p, ren1 xC c.q, ren1 xD c.p, ren1 xD c.q,
    ren1 xM2 c.p, ren1 xM2 c.q, ren1 xM4 c.p, ren1 xM4 c.q]
  have hfac3_ne : ∀ P ∈ facs3, P ≠ 0 := by
    intro P hP; simp only [facs3, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hG2_ne
    · exact hren1_ne xA c.p c.hp_ne hy.1 hz.1
    · exact hren1_ne xA c.q c.hq_ne hy.2 hz.2
    · exact hren1_ne xC c.p c.hp_ne hy.1 hz.1
    · exact hren1_ne xC c.q c.hq_ne hy.2 hz.2
    · exact hren1_ne xD c.p c.hp_ne hy.1 hz.1
    · exact hren1_ne xD c.q c.hq_ne hy.2 hz.2
    · exact hren1_ne xM2 c.p c.hp_ne hy.1 hz.1
    · exact hren1_ne xM2 c.q c.hq_ne hy.2 hz.2
    · exact hren1_ne xM4 c.p c.hp_ne hy.1 hz.1
    · exact hren1_ne xM4 c.q c.hq_ne hy.2 hz.2
  have hfac3_not : ∀ P ∈ facs3, a04V ∉ P.vars ∧ v00010 ∉ P.vars ∧ xB ∉ P.vars := by
    intro P hP; simp only [facs3, List.mem_cons, List.mem_nil_iff, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hG2_a04, hG2_v00, hG2_xB⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.1 _, hren1_not _ _ h4_disj.1.symm _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.1 _, hren1_not _ _ h4_disj.1.symm _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.2.1 _, hren1_not _ _ h4_disj.2.1.symm _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.2.1 _, hren1_not _ _ h4_disj.2.1.symm _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.2.2.2 _, hren1_not _ _ h4_disj.2.2.1.symm _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.2.2.2.2.2.2 _, hren1_not _ _ h4_disj.2.2.1.symm _⟩
    · exact ⟨hren1_not _ _ hxM_disj.1 _, hren1_not _ _ hxM_disj.2.1 _, hren1_not _ _ hxM_disj.2.2.1 _⟩
    · exact ⟨hren1_not _ _ hxM_disj.1 _, hren1_not _ _ hxM_disj.2.1 _, hren1_not _ _ hxM_disj.2.2.1 _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.1 _⟩
    · exact ⟨hren1_not _ _ hxM_disj.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.1 _, hren1_not _ _ hxM_disj.2.2.2.2.2.1 _⟩
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr (List.prod_ne_zero (fun h0 ↦ hfac3_ne 0 h0 rfl))
  let a : InitialData 4 K := update a₀ a04V 0
  have ha04 : a a04V = 0 := update_self a04V 0 a₀
  have hev_fac3 : ∀ P ∈ facs3, eval a P ≠ 0 := fun P hP ↦ by
    have h0 : eval a₀ P ≠ 0 := fun h ↦ ha₀ (by rw [map_list_prod]; exact List.prod_eq_zero (List.mem_map.mpr ⟨P, hP, h⟩))
    have heq : eval a P = eval a₀ P := eval_eq_of_eq_on_vars fun w hw ↦ by
      dsimp only [a]; rw [update_of_ne (fun (e : w = a04V) ↦ by subst e; exact (hfac3_not P hP).1 hw)]
    rwa [heq]
  have hG1_sl : polyInVar xB a G1 ≠ 0 := hG2_ev a (hev_fac3 G2 (by simp [facs3]))
  -- Pick TWO good values `b₁, b₂` for `xB` with `F1 b₁ ≠ F1 b₂`!
  obtain ⟨b₁, b₂, hb1, hb2, hpb1, hqb1, hpb2, hqb2, hFb_ne⟩ :=
    exists_two_distinct_mobius_vals 0 (c.hp_deg 0) (c.hq_deg 0) (0 : Fin 3 → K)
      (hWx_const 0) (polyInVar xB a G1).roots.toFinset
  -- Show for ANY good `b` (with `eval (update a xB b) G1 ≠ 0` and `F1 b ≠ 0`),
  -- `F1 b * F1 (a xD) = F1 (a xA) * F1 (a xC)`!
  have hrel_b (b : K) (hbG1 : eval (update a xB b) G1 ≠ 0) (hFb_ne0 : F1 b ≠ 0) :
      F1 b * F1 (a xD) = F1 (a xA) * F1 (a xC) := by
    let ab : InitialData 4 K := update a xB b
    have hGE_sl : polyInVar v00010 ab G_Einv ≠ 0 := hG1_ev ab hbG1
    obtain ⟨t₁, t₂, ht1, ht2, hpt1, hqt1, hpt2, hqt2, hFt_ne⟩ :=
      exists_two_distinct_mobius_vals 0 (c.hp_deg 0) (c.hq_deg 0) (0 : Fin 3 → K)
        (hWx_const 0) (polyInVar v00010 ab G_Einv).roots.toFinset
    have hpt_t (t : K) (ht : t ∉ (polyInVar v00010 ab G_Einv).roots.toFinset) :
        -(F1 (ab (upperInitMap 1 (tupleM 0))) * F1 (ab (upperInitMap 1 (tupleBot 0)))) /
          (F1 (ab (upperInitMap 1 (tuple0 0))) * F1 (ab (upperInitMap 1 (tuple3 0)))) -
        F1 (a xM2) / F1 (ab (upperInitMap 2 (tuple0 0))) * (-F1 (a xC) / F1 (a xD)) =
        (-F1 (a xM2) / F1 (a xM4)) * (1 / F1 (a xA) + (-F1 (a xC) / F1 (a xD)) / F1 b) * F1 t := by
      let abt : InitialData 4 K := update ab v00010 t
      have ha04t : abt a04V = 0 := by
        dsimp only [abt, ab]; rw [update_of_ne v00010_disjoint.1.symm, update_of_ne h4_disj.2.2.2.1.symm, ha04]
      have hGt : eval abt G_Einv ≠ 0 := fun h ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hGE_sl).mpr
        (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h)))
      have heq := hGE_ev abt ha04t hGt
      dsimp only at heq
      simp only [hfval_0] at heq
      have hU_0 (r : Fin 5) (u : NonTop4) (hw : Cube.weight u.1 ≤ 2) :
          upperProf Q abt r u = abt (upperInitMap r u) := by
        have hlt := upperInitMap_weight_lt4 r u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperInitMap_val_of_le2 r u hw]
      simp only [Function.comp_apply,
        hU_0 1 (tupleM 0) tupleM_0_le2, hU_0 1 (tupleBot 0) (tupleBot_le2 0),
        hU_0 1 (tuple0 0) (tuple0_le2 0), hU_0 1 (tuple3 0) (tuple3_le2 0),
        hU_0 2 (tupleM 0) tupleM_0_le2, hU_0 2 (tupleBot 0) (tupleBot_le2 0),
        hU_0 2 (tuple0 0) (tuple0_le2 0), hU_0 2 (tuple3 0) (tuple3_le2 0)] at heq
      -- Simplify each vertex at `abt = update (update a xB b) v00010 t`!
      have hv_fix (w : InitialVertex 4) (hw : w ≠ v00010) : abt w = ab w := by
        dsimp only [abt]; rw [update_of_ne hw]
      have hv_fix2 (w : InitialVertex 4) (h1 : w ≠ v00010) (h2 : w ≠ xB) : abt w = a w := by
        dsimp only [abt, ab]; rw [update_of_ne h1, update_of_ne h2]
      rw [hv_fix _ (v00010_disjoint.2.2.2.2.2.1 (tupleM 0) tupleM_0_le2).1,
        hv_fix _ (v00010_disjoint.2.2.2.2.2.1 (tupleBot 0) (tupleBot_le2 0)).1,
        hv_fix _ (v00010_disjoint.2.2.2.2.2.1 (tuple0 0) (tuple0_le2 0)).1,
        hv_fix _ (v00010_disjoint.2.2.2.2.2.1 (tuple3 0) (tuple3_le2 0)).1,
        hv_fix _ (v00010_disjoint.2.2.2.2.2.1 (tuple0 0) (tuple0_le2 0)).2,
        show abt (upperInitMap 2 (tupleM 0)) = a xM2 from hv_fix2 xM2 hxM_disj.2.1 hxM_disj.2.2.1,
        show abt (upperInitMap 2 (tuple3 0)) = a xA from hv_fix2 xA hxM_disj.2.2.2.2.2.2.2.1 h4_disj.1.symm,
        show abt (lowerInitSub 0 (tuple0 0)) = a xC from hv_fix2 xC hxM_disj.2.2.2.2.2.2.2.2.2.1 h4_disj.2.1.symm,
        show abt (lowerInitSub 0 (tupleM 0)) = a xD from hv_fix2 xD hxM_disj.2.2.2.2.2.2.2.2.2.2.2 h4_disj.2.2.1.symm,
        show abt (lowerInitSub 4 (tupleM 0)) = a xM4 from hv_fix2 xM4 hxM_disj.2.2.2.2.1 hxM_disj.2.2.2.2.2.1,
        show abt (upperInitMap 2 (tupleBot 0)) = b by dsimp only [abt, ab]; rw [update_of_ne h4_disj.2.2.2.2, update_self],
        show abt (lowerInitSub 4 (tuple3 0)) = t by
          dsimp only [abt]; rw [show lowerInitSub 4 (tuple3 0) = v00010 from rfl, update_self]] at heq
      linear_combination heq
    have he1 := hpt_t t₁ ht1
    have he2 := hpt_t t₂ ht2
    have hdiff : (-F1 (a xM2) / F1 (a xM4)) * (1 / F1 (a xA) + (-F1 (a xC) / F1 (a xD)) / F1 b) *
        (F1 t₁ - F1 t₂) = 0 := by linear_combination he2 - he1
    have hFt_ne' : F1 t₁ ≠ F1 t₂ := by
      have hupd_eq (t : K) : update (0 : Fin 3 → K) 0 t = ![t, 0, 0] := by
        funext i; fin_cases i <;> simp
      rwa [hupd_eq t₁, hupd_eq t₂] at hFt_ne
    have hfM2_ne : F1 (a xM2) ≠ 0 := div_ne_zero
      (by simpa [hev_ren1 xM2 c.p hy.1 hz.1] using hev_fac3 (ren1 xM2 c.p) (by simp [facs3]))
      (by simpa [hev_ren1 xM2 c.q hy.2 hz.2] using hev_fac3 (ren1 xM2 c.q) (by simp [facs3]))
    have hfM4_ne : F1 (a xM4) ≠ 0 := div_ne_zero
      (by simpa [hev_ren1 xM4 c.p hy.1 hz.1] using hev_fac3 (ren1 xM4 c.p) (by simp [facs3]))
      (by simpa [hev_ren1 xM4 c.q hy.2 hz.2] using hev_fac3 (ren1 xM4 c.q) (by simp [facs3]))
    have hbr0 : 1 / F1 (a xA) + (-F1 (a xC) / F1 (a xD)) / F1 b = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hFt_ne'))).resolve_left
        (div_ne_zero (neg_ne_zero.mpr hfM2_ne) hfM4_ne)
    have hfA_ne : F1 (a xA) ≠ 0 := div_ne_zero
      (by simpa [hev_ren1 xA c.p hy.1 hz.1] using hev_fac3 (ren1 xA c.p) (by simp [facs3]))
      (by simpa [hev_ren1 xA c.q hy.2 hz.2] using hev_fac3 (ren1 xA c.q) (by simp [facs3]))
    have hfD_ne : F1 (a xD) ≠ 0 := div_ne_zero
      (by simpa [hev_ren1 xD c.p hy.1 hz.1] using hev_fac3 (ren1 xD c.p) (by simp [facs3]))
      (by simpa [hev_ren1 xD c.q hy.2 hz.2] using hev_fac3 (ren1 xD c.q) (by simp [facs3]))
    have hmul : (1 / F1 (a xA) + (-F1 (a xC) / F1 (a xD)) / F1 b) * (F1 (a xA) * F1 (a xD) * F1 b) = 0 := by
      rw [hbr0, zero_mul]
    have hsimp : (1 / F1 (a xA) + (-F1 (a xC) / F1 (a xD)) / F1 b) * (F1 (a xA) * F1 (a xD) * F1 b) =
        F1 b * F1 (a xD) - F1 (a xA) * F1 (a xC) := by
      calc (1 / F1 (a xA) + (-F1 (a xC) / F1 (a xD)) / F1 b) * (F1 (a xA) * F1 (a xD) * F1 b)
          = (1 / F1 (a xA) * F1 (a xA)) * (F1 (a xD) * F1 b) +
            ((-F1 (a xC) / F1 (a xD)) / F1 b * F1 b * F1 (a xD)) * F1 (a xA) := by ring
        _ = F1 b * F1 (a xD) - F1 (a xA) * F1 (a xC) := by
            rw [div_mul_cancel₀ _ hfA_ne, div_mul_cancel₀ _ hFb_ne0, div_mul_cancel₀ _ hfD_ne]; ring
    exact sub_eq_zero.mp (hsimp.symm.trans hmul)
  have hupd_eq (b : K) : update (0 : Fin 3 → K) 0 b = ![b, 0, 0] := by
    funext i; fin_cases i <;> simp
  rw [hupd_eq b₁] at hpb1 hqb1
  rw [hupd_eq b₂] at hpb2 hqb2
  rw [hupd_eq b₁, hupd_eq b₂] at hFb_ne
  have hb1_G1 : eval (update a xB b₁) G1 ≠ 0 := fun h ↦ hb1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG1_sl).mpr
    (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h)))
  have hb2_G1 : eval (update a xB b₂) G1 ≠ 0 := fun h ↦ hb2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hG1_sl).mpr
    (by rw [Polynomial.IsRoot.def, eval_polyInVar]; exact h)))
  have he1 := hrel_b b₁ hb1_G1 (div_ne_zero hpb1 hqb1)
  have he2 := hrel_b b₂ hb2_G1 (div_ne_zero hpb2 hqb2)
  have hfD_ne : F1 (a xD) ≠ 0 := div_ne_zero
    (by simpa [hev_ren1 xD c.p hy.1 hz.1] using hev_fac3 (ren1 xD c.p) (by simp [facs3]))
    (by simpa [hev_ren1 xD c.q hy.2 hz.2] using hev_fac3 (ren1 xD c.q) (by simp [facs3]))
  exact hFb_ne (mul_right_cancel₀ hfD_ne (he1.trans he2.symm))

end TopB0Part3a

end
end IntegrableSystems.BHCC.GlobalO1Branch2W2

