module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaBezout
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1

/-!
# Master Unification: Stratum 5c (`(∞, ∞)`: `topA ≡ 0 ∧ topB ≡ 0`) in All Degrees `d ≤ 16`

This module is the unified entry point for `GlobalO1LevelInf`, packaging the complete suite of
pure-kernel Lean 4 theorems for **Stratum 5c (`(∞, ∞)`: `layerPoly P = 0 ∧ topA P ≡ 0 ∧ topB P ≡ 0`)**
of Branch II Subcase II.1 across ALL degrees `d ≤ 16`:

1. **`LevelInfStratum5c P`:** exact predicate matching Stratum 5c of
   `GlobalO1LevelIdeal.allDegCandidate_levelIdeal_stratification`.
2. **`LevelInfConstraints P` & `allDegCandidate_levelInf_constraints` / `isBHCCPoly_levelInf_constraints`:**
   Bundled unconditional all-degree (`d ≤ 16`) constraints over ANY infinite field `K` (and for
   every `IsBHCCPoly P` over `[IsAlgClosed K] [CharZero K]`):
   - **Indeterminacy Elimination (`indet_elim_S0`):** universal `c₀`-independent cross identity on `Σ₀(S₀)`;
   - **Complete Elimination of Leaf `(γ)` (`not_upper0_zero_of_S1_nonvanish`):** `W₀(P)|_{S₁} ≠ 0`
     unconditionally precludes `upperA4 0|_{Σ₀(S₀)} = 0 ∧ upperB4 0|_{Σ₀(S₀)} = 0`;
   - **Leaf `(β)` Wronskian Collapse (`wronskian_S1_dir1_dir3`):** `W₀(P)|_{S₁} ≠ 0` forces BOTH
     `W₁(P)|_{S₁} = 0` AND `W₃(P)|_{S₁} = 0`;
   - **Irreducible `Ω₆` Obstruction (`not_omega6W2_dvd_both`):** `Ω₆(W₂)` (proved irreducible and
     prime over EVERY field `K`) cannot divide both `topASub P` and `topBSub P`;
   - **Leaf `(α)` Exact `Ω₆` Factorization, Cross-Cancellation & Linear Bézout Pole Divisibility:**
     on `{W₁ = x₁⁴}`, vanishing on all four `S₁`-blocks forces `topASub P = α · Ω₆` and
     `topBSub P = β · Ω₆`, exact `Ω₆`-cancelled cross-identity and `W₁`-Wronskian annihilation on
     `W₁ = x₁⁵`, and the linear Bézout unbounded-pole dichotomy (`leafAlpha_linear_pole_divisibility`);
   - **Regime `I₁` → `REV` Weight-2 Collapse:** `P|_{W₁ = x₁⁴} = 0` forces `Q = complementPoly P`
     to vanish on `S_{W₃_all}`, collapsing `wronskianSub Q` on every 3-of-6 weight-2 block and
     forcing full `{W₂ = x₂⁶}` proportionality of `(topASub Q, topBSub Q)` in `y`.
3. **`allDegCandidate_levelInf_exhaustive_reduction`:**
   Unconditional exhaustive 3-branch pure-kernel reduction of Stratum 5c into Regime `I₁`,
   Leaf `(α)`, and Leaf `(β)` (with Leaf `(γ)` completely eliminated).
4. **`allDegCandidate_levelInf_five_orbit_pair`:**
   Direct composition with `allDegCandidate_levelIdeal_five_orbit` across `P` and `complementPoly P`.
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

section MasterLevelInf

variable {K : Type*} [Field K]

/-- Predicate matching **Stratum 5c (`(∞, ∞)`)** of `allDegCandidate_levelIdeal_stratification`. -/
def LevelInfStratum5c (P : MvPolynomial (Vertex 4) K) : Prop :=
  layerPoly P = 0 ∧
  (∀ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ = 0) ∧
  (∀ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ = 0)

/-- Predicate asserting that `P` vanishes on all four `S₁`-blocks of `{W₁ = x₁⁴}` (Leaf `(α)`). -/
def VanishFourS1Blocks (P : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ x₀ x₁ t w3 w4 w5 y,
    eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
    eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0) ∧
  (∀ x₀ x₁ t w1 w2 w5 y,
    eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
    eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0) ∧
  (∀ x₀ x₁ t w0 w2 w4 y,
    eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
    eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0) ∧
  (∀ x₀ x₁ t w0 w1 w3 y,
    eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
    eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)

/-- Predicate asserting that `P` belongs to **Regime `I₁`** (`P|_{W₁ = x₁⁴} = 0`). -/
def InRegimeI1 (P : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ x : Vertex 4 → K,
    (∀ v : Vertex 4, Cube.weight v = 1 → x v = x ![true, false, false, false]) →
    eval x P = 0

/-- Bundled unconditional all-degree (`d ≤ 16`) pure-kernel constraints for EVERY `AllDegCandidate P`
in **Stratum 5c (`(∞, ∞)`)** over ANY infinite field `K`. -/
structure LevelInfConstraints (P : MvPolynomial (Vertex 4) K) : Prop where
  /-- **5D Indeterminacy Elimination on `Σ₀(S₀)`:** universal `c₀`-independent cross identity. -/
  indet_elim_S0 :
    ∀ {i : Fin 5}, (0 : Fin 5) ≠ i → ∀ (c₀ : K) (a : InitialData 4 K),
      (∃ y : (Fin 3 ⊕ Fin 4) → K, ∀ v : NonTop4, lower4 a 0 v.1 = y (collapseS0 v)) →
      eval a (crossSubst4 (polyFn P) 0 c₀ i) = 0
  /-- **Complete Elimination of Leaf `(γ)`:** whenever `W₀(P)|_{S₁} ≠ 0`, `(upperA4 0, upperB4 0)`
  cannot vanish identically on `Σ₀(S₀)`. -/
  not_upper0_zero_of_S1_nonvanish :
    (∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0) →
    rename φS0 (upperA4 (polyFn P) 0) ≠ 0 ∨ rename φS0 (upperB4 (polyFn P) 0) ≠ 0
  /-- **Leaf `(β)` Wronskian Collapse:** whenever `W₀(P)|_{S₁} ≠ 0`, BOTH `W₁(P)|_{S₁} = 0` AND
  `W₃(P)|_{S₁} = 0` identically. -/
  wronskian_S1_dir1_dir3 :
    (∃ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0) →
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 1, lagW3_ne_top4V 1⟩) = 0) ∧
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
      (wronskianSub P ⟨lagW3 3, lagW3_ne_top4V 3⟩) = 0)
  /-- **Irreducible `Ω₆` Obstruction:** `omega6W2` cannot divide both `topASub P` and `topBSub P`. -/
  not_omega6W2_dvd_both : ¬ (omega6W2 ∣ topASub P ∧ omega6W2 ∣ topBSub P)
  /-- **Leaf `(α)` Exact `Ω₆` Factorization on `{W₁ = x₁⁴}`.** -/
  leafAlpha_omega6_factorization :
    VanishFourS1Blocks P →
    ∀ (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K),
      eval (w1DiagProfile x₀ x₁ w y) (topASub P) =
        eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) * eval w omega6Poly ∧
      eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
        eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly
  /-- **Leaf `(α)` Exact `Ω₆`-Cancelled Cross-Identity on `W₁ = x₁⁵`.** -/
  leafAlpha_cross :
    VanishFourS1Blocks P →
    ∀ (i j : Fin 5) (x₀ x₁ : K) (a : InitialData 4 K),
      (∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0) →
      eval (leafAlphaUpperProf P x₀ x₁ a i) (topASub P) *
        eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) =
      eval (leafAlphaUpperProf P x₀ x₁ a i) (topBSub P) *
        eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P)
  /-- **Leaf `(α)` Linear Bézout Unbounded-Pole Divisibility Dichotomy.** -/
  leafAlpha_pole_divisibility :
    VanishFourS1Blocks P →
    ∀ (x₀ x₁ c : K),
      (∃ y₀ : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0) →
      (∀ y : Fin 4 → K, eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) =
        -c * eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P)) →
      (rename (lowerInitSub 0) (omega6W2 (K := K)) ∣
        (aeval (w1PerturbSub x₀ x₁) (leafAlphaBezoutM P)).coeff 0) ∨
      (∀ (u₀ : K) (w : Fin 6 → K) (y : Fin 4 → K),
        eval (w1OneFreeProfile x₀ x₁ u₀ w y) (wronskianSub P w3_0Sub) = 0) ∨
      (omega6W2 ∣ aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topASub P)) ∧
       omega6W2 ∣ aeval (w1ConstSub x₀ x₁) (pderiv lagW1_0 (topBSub P)))
  /-- **Regime `I₁` → `REV` Weight-2 Diagonal Proportionality:**
  if `P ∈ I₁` and `upper m.succ` of `Q = complementPoly P` does not vanish identically on
  `Σ_{m.succ}(S_{W₃_all})` for each `m : Fin 4`, then `(topASub Q, topBSub Q)` are identically
  proportional in `y` across `{W₂ = x₂⁶}`. -/
  regimeI1_rev_proportional :
    InRegimeI1 P →
    (∀ m : Fin 4,
      rename (φSW3 m.succ) (upperA4 (polyFn (complementPoly P)) m.succ) ≠ 0 ∨
      rename (φSW3 m.succ) (upperB4 (polyFn (complementPoly P)) m.succ) ≠ 0) →
    ∀ (x₀ : K) (u : Fin 4 → K) (x₂ : K) (y y' : Fin 4 → K),
      eval (w2DiagProfile x₀ u x₂ y) (topASub (complementPoly P)) *
        eval (w2DiagProfile x₀ u x₂ y') (topBSub (complementPoly P)) =
      eval (w2DiagProfile x₀ u x₂ y) (topBSub (complementPoly P)) *
        eval (w2DiagProfile x₀ u x₂ y') (topASub (complementPoly P))

/-- **Master Pure-Kernel Stratum 5c Package (`allDegCandidate_levelInf_constraints`):**
Every `AllDegCandidate P` of arbitrary degree `d ≤ 16` over ANY infinite field `K` in Stratum 5c
(`topA ≡ 0 ∧ topB ≡ 0`) satisfies the full `LevelInfConstraints P` package! -/
theorem allDegCandidate_levelInf_constraints [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) :
    LevelInfConstraints P where
  indet_elim_S0 := fun hij c₀ a ha ↦ indet_elim_S0 h h5c.2.1 h5c.2.2 hij c₀ a ha
  not_upper0_zero_of_S1_nonvanish := fun hW0 ↦ not_upper0_zero_of_S1_nonvanish h hW0
  wronskian_S1_dir1_dir3 := fun hW0 ↦ wronskian_S1_dir1_dir3_of_dir0_ne_zero h h5c.2.1 h5c.2.2 hW0
  not_omega6W2_dvd_both := fun ⟨hA, hB⟩ ↦ not_omega6W2_dvd_both_topAB h hA hB
  leafAlpha_omega6_factorization := fun ⟨hS0, hS1, hS2, hS3⟩ x₀ x₁ w y ↦ by
    have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
      degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
    have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
      degreeOf_restrictNonTop_le h.multiAffine v
    constructor
    · rw [eval_w1DiagAlpha]
      exact w1Diag_eq_mul_omega6 hA1 x₀ x₁ y
        (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 y).1)
        (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 y).1)
        (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 y).1)
        (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 y).1) w
    · rw [eval_w1DiagBeta]
      exact w1Diag_eq_mul_omega6 hB1 x₀ x₁ y
        (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 y).2)
        (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 y).2)
        (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 y).2)
        (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 y).2) w
  leafAlpha_cross := fun ⟨hS0, hS1, hS2, hS3⟩ i j x₀ x₁ a hα ↦
    leafAlpha_W1_const_cross h hS0 hS1 hS2 hS3 i j x₀ x₁ a hα
  leafAlpha_pole_divisibility := fun ⟨hS0, hS1, hS2, hS3⟩ x₀ x₁ c hα_ne hprop ↦
    leafAlpha_linear_pole_divisibility h hS0 hS1 hS2 hS3 x₀ x₁ c hα_ne hprop
  regimeI1_rev_proportional := fun hI1 hup ↦ I1_complement_w2Diag_proportional h hI1 hup

/-- Direct corollary for every `IsBHCCPoly P` over an algebraically closed characteristic-zero field! -/
theorem isBHCCPoly_levelInf_constraints [IsAlgClosed K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : IsBHCCPoly P) (h5c : LevelInfStratum5c P) :
    LevelInfConstraints P :=
  allDegCandidate_levelInf_constraints (allDegCandidate_of_isBHCCPoly h).1 h5c

/-- **Unconditional Exhaustive Pure-Kernel Reduction of Stratum 5c (`(∞, ∞)`):**
Every `AllDegCandidate P` of arbitrary degree `d ≤ 16` over ANY infinite field `K` in Stratum 5c
(`topA ≡ 0 ∧ topB ≡ 0`) falls into one of THREE sharp, constrained branches (with Leaf `(γ)`
completely eliminated by `not_upper0_zero_of_S1_nonvanish`):
1. **Regime `I₁`:** `P|_{W₁ = x₁⁴} = 0`, whence `Q = complementPoly P` vanishes identically on
   `S_{W₃_all}`, and either some `upper m.succ` vanishes identically on `Σ_{m.succ}(S_{W₃_all})`
   or `(topASub Q, topBSub Q)` are identically proportional in `y` across `{W₂ = x₂⁶}`.
2. **Leaf `(α)`:** `P ∉ I₁` and `VanishFourS1Blocks P`, whence `topASub P = α · Ω₆` and
   `topBSub P = β · Ω₆` on `{W₁ = x₁⁴}`, satisfying exact `Ω₆`-cancelled cross-identity on
   `W₁ = x₁⁵`, `¬ (omega6W2 ∣ topASub P ∧ omega6W2 ∣ topBSub P)`, and `leafAlpha_linear_pole_divisibility`.
3. **Leaf `(β)`:** `¬ VanishFourS1Blocks P` (hence `¬ InRegimeI1 P`), and EITHER
   `W₀(P)|_{S₁} = 0` identically OR (`W₀(P)|_{S₁} ≠ 0`, `upper 0|_{Σ₀(S₀)} ≠ 0`, AND BOTH
   `W₁(P)|_{S₁} = 0` AND `W₃(P)|_{S₁} = 0` identically)! -/
theorem allDegCandidate_levelInf_exhaustive_reduction [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) :
    -- Branch 1: Regime `I₁` (`P|_{W₁ = x₁⁴} = 0`) + `REV` collapse
    (InRegimeI1 P ∧
      (∀ y : Vertex 4 → K,
        eval (fun v : NonTop4 ↦ y (collapseSW3All v)) (topASub (complementPoly P)) = 0 ∧
        eval (fun v : NonTop4 ↦ y (collapseSW3All v)) (topBSub (complementPoly P)) = 0) ∧
      ((∃ m : Fin 4,
          rename (φSW3 m.succ) (upperA4 (polyFn (complementPoly P)) m.succ) = 0 ∧
          rename (φSW3 m.succ) (upperB4 (polyFn (complementPoly P)) m.succ) = 0) ∨
       (∀ (x₀ : K) (u : Fin 4 → K) (x₂ : K) (y y' : Fin 4 → K),
          eval (w2DiagProfile x₀ u x₂ y) (topASub (complementPoly P)) *
            eval (w2DiagProfile x₀ u x₂ y') (topBSub (complementPoly P)) =
          eval (w2DiagProfile x₀ u x₂ y) (topBSub (complementPoly P)) *
            eval (w2DiagProfile x₀ u x₂ y') (topASub (complementPoly P))))) ∨
    -- Branch 2: Leaf `(α)` (`¬ InRegimeI1 P`, all four `S₁`-blocks vanish, `Ω₆` factorization)
    (¬ InRegimeI1 P ∧ VanishFourS1Blocks P ∧
      (∀ (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K),
        eval (w1DiagProfile x₀ x₁ w y) (topASub P) =
          eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) * eval w omega6Poly ∧
        eval (w1DiagProfile x₀ x₁ w y) (topBSub P) =
          eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) * eval w omega6Poly) ∧
      ¬ (omega6W2 ∣ topASub P ∧ omega6W2 ∣ topBSub P)) ∨
    -- Branch 3: Leaf `(β)` (`¬ VanishFourS1Blocks P`, Leaf `(γ)` eliminated, `W₁ = W₃ = 0` on `S₁`)
    (¬ VanishFourS1Blocks P ∧
      ((∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
          (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0) ∨
       ((rename φS0 (upperA4 (polyFn P) 0) ≠ 0 ∨ rename φS0 (upperB4 (polyFn P) 0) ≠ 0) ∧
        (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
          (wronskianSub P ⟨lagW3 1, lagW3_ne_top4V 1⟩) = 0) ∧
        (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
          (wronskianSub P ⟨lagW3 3, lagW3_ne_top4V 3⟩) = 0)))) := by
  classical
  have hC := allDegCandidate_levelInf_constraints h h5c
  by_cases hI1 : InRegimeI1 P
  · left
    obtain ⟨hQA, hQB⟩ := complementPoly_vanish_SW3All_of_vanish_W1All h.multiAffine hI1
    refine ⟨hI1, fun y ↦ ⟨hQA y, hQB y⟩, ?_⟩
    by_cases hup : ∀ m : Fin 4,
        rename (φSW3 m.succ) (upperA4 (polyFn (complementPoly P)) m.succ) ≠ 0 ∨
        rename (φSW3 m.succ) (upperB4 (polyFn (complementPoly P)) m.succ) ≠ 0
    · exact Or.inr (hC.regimeI1_rev_proportional hI1 hup)
    · push Not at hup
      exact Or.inl hup
  · by_cases h4S1 : VanishFourS1Blocks P
    · exact Or.inr (Or.inl ⟨hI1, h4S1, hC.leafAlpha_omega6_factorization h4S1, hC.not_omega6W2_dvd_both⟩)
    · right; right
      refine ⟨h4S1, ?_⟩
      by_cases hW0 : ∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v))
          (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0
      · exact Or.inl hW0
      · push Not at hW0
        obtain ⟨hW1, hW3⟩ := hC.wronskian_S1_dir1_dir3 hW0
        exact Or.inr ⟨hC.not_upper0_zero_of_S1_nonvanish hW0, hW1, hW3⟩

/-- **5-Orbit Stratum 5c Interface Theorem (`allDegCandidate_levelInf_five_orbit_pair`):**
Composes directly with `allDegCandidate_levelIdeal_five_orbit`: for any `AllDegCandidate P` over
`[Field K] [CharZero K]` where BOTH `P` and `complementPoly P` lie in Stratum 5c, BOTH satisfy
`LevelInfConstraints` simultaneously alongside the full 5-orbit `LevelIdealConstraints`! -/
theorem allDegCandidate_levelInf_five_orbit_pair [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (h5cP : LevelInfStratum5c P)
    (h5cREV : LevelInfStratum5c (complementPoly P)) :
    LevelInfConstraints P ∧
    LevelInfConstraints (complementPoly P) ∧
    LevelIdealConstraints P ∧
    LevelIdealConstraints (complementPoly P) ∧
    LevelIdealConstraints (invertPoly P) := by
  obtain ⟨hP, hREV, hINV, _, _⟩ := allDegCandidate_levelIdeal_five_orbit h h5cP.1
  exact ⟨allDegCandidate_levelInf_constraints h h5cP,
    allDegCandidate_levelInf_constraints (allDegCandidate_complementPoly h) h5cREV,
    hP, hREV, hINV⟩

end MasterLevelInf

end IntegrableSystems.BHCC.GlobalO1LevelInf
