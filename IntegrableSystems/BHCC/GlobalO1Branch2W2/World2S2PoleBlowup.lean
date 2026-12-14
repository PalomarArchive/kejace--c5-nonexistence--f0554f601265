module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.BalancedExclusion
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2AllDeg

/-!
# World II Subcase S2: blow-up at pole triples (lane L7f)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`. It adds one kernel-checked tool
and a third split of S2 into two named residual statements.

A *pole triple* of `P` is a triple `(x₀, x₁, x₂)` such that `P` vanishes on every layered profile
`(x₀, x₁, x₂, t, z)`, for all `t` and all top values `z` (`PoleTriple`). At a pole triple the five
lower faces of layered initial data are indeterminate for every weight-3 value `t`. In World II
(`allDegDisc = 0`, `wronskian0 (REV Q) = 0`) the triples `(ψ(x₁, x₂), x₁, x₂)` on the pole of the
lower solve are of this kind (informal remark; see `docs/conjectures/o1-branch2-world2.md`, §11).

The tool is the order-1 blow-up of the level-ideal track (`GlobalO1LevelIdeal.BalancedExclusion`),
which is stated there for `layerPoly P = 0`. Its proof uses `layerPoly P = 0` only at one triple.
Here it is stated for a single pole triple:

* `topPropAt_of_poleTriple_of_minor_ne_zero`: if `(x₀, x₁, x₂)` is a pole triple and the order-1
  diagonal derivative vectors of `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` at `x₃` are linearly
  independent, then `topB P x₁ x₂ x₃` and `topA P x₁ x₂ x₃` are proportional on all of `K⁴`
  (`TopPropAt`). So the top solve of `P` on the profile "bottom `x₁`, weight 1 `x₂`, weight 2 `x₃`,
  weight 3 free" does not depend on the four weight-3 values.

Third split of S2: `hypWorldIIS2_of_pole_split`, from `HypWorldIIS2PoleIndep` and
`HypWorldIIS2PoleProp`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section PoleBlowup

variable {K : Type*} [Field K]

/-- `(x₀, x₁, x₂)` is a pole triple of `P`: the weight-3 restrictions `topA P x₀ x₁ x₂` and
`topB P x₀ x₁ x₂` vanish on the whole diagonal. Equivalently, `P` vanishes on every layered
profile `(x₀, x₁, x₂, t, z)`. -/
def PoleTriple (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) : Prop :=
  (∀ t : K, eval (fun _ ↦ t) (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) = 0) ∧
  (∀ t : K, eval (fun _ ↦ t) (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) = 0)

/-- `topB P x₁ x₂ x₃` and `topA P x₁ x₂ x₃` are proportional on all of `K⁴`. -/
def TopPropAt (P : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) : Prop :=
  ∀ y w : Fin 4 → K,
    eval y (GlobalO1LevelIdeal.topB P x₁ x₂ x₃) * eval w (GlobalO1LevelIdeal.topA P x₁ x₂ x₃) =
    eval w (GlobalO1LevelIdeal.topB P x₁ x₂ x₃) * eval y (GlobalO1LevelIdeal.topA P x₁ x₂ x₃)

/-- A triple at which the layer slope `A` and the layer constant term `B` vanish for every
weight-3 value is a pole triple. -/
theorem poleTriple_of_allDegA_allDegB {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ : K} (hA : ∀ t : K, eval ![x₀, x₁, x₂, t] (allDegA P) = 0)
    (hB : ∀ t : K, eval ![x₀, x₁, x₂, t] (allDegB P) = 0) : PoleTriple P x₀ x₁ x₂ := by
  have hlayer (t z : K) :
      eval (GlobalO1LevelIdeal.topProfile x₀ x₁ x₂ (fun _ ↦ t) z) P = 0 := by
    rw [GlobalO1LevelIdeal.topProfile_diag, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
    have hcs : ((![x₀, x₁, x₂, t, z] : Fin 5 → K) ∘ Fin.castSucc) = ![x₀, x₁, x₂, t] := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hcs, hA t, hB t]
    ring
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t) 1
    have h0 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t) 0
    rw [hlayer t 1] at h1
    rw [hlayer t 0] at h0
    linear_combination h0 - h1
  · have h0 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₀ x₁ x₂ (fun _ ↦ t) 0
    rw [hlayer t 0] at h0
    linear_combination -h0

/-- **Order-1 blow-up at one pole triple.** Let `P` be multiaffine with vanishing cross
polynomials, and let `(x₀, x₁, x₂)` be a pole triple. If some `2 × 2` minor of the order-1 diagonal
derivative vectors of `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` at `x₃` is nonzero, then
`topB P x₁ x₂ x₃` and `topA P x₁ x₂ x₃` are proportional on all of `K⁴`.

This is the pointwise form of
`GlobalO1LevelIdeal.diagTaylor1_proportional_of_layerPoly_eq_zero`. -/
theorem topPropAt_of_poleTriple_of_minor_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    {x₀ x₁ x₂ x₃ : K} (hpole : PoleTriple P x₀ x₁ x₂) {m₁ m₂ : Fin 4}
    (hdet :
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m₁ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m₂ ≠
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m₂ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m₁) :
    TopPropAt P x₁ x₂ x₃ := by
  classical
  let a : Fin 4 → K :=
    GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂)
  let b : Fin 4 → K :=
    GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂)
  have hdet' : a m₁ * b m₂ - a m₂ * b m₁ ≠ 0 := sub_ne_zero.mpr hdet
  have hAMA := GlobalO1LevelIdeal.isMultiAffine_topA hMA x₀ x₁ x₂
  have hBMA := GlobalO1LevelIdeal.isMultiAffine_topB hMA x₀ x₁ x₂
  have ha_sum : ∑ m : Fin 4, a m = 0 :=
    GlobalO1LevelIdeal.diagTaylor1Vec_sum_eq_zero hAMA hpole.1 x₃
  have hb_sum : ∑ m : Fin 4, b m = 0 :=
    GlobalO1LevelIdeal.diagTaylor1Vec_sum_eq_zero hBMA hpole.2 x₃
  have hab_ind : LinearIndependent K ![a, b] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    have he1 : g 0 * a m₁ + g 1 * b m₁ = 0 := congrFun hg m₁
    have he2 : g 0 * a m₂ + g 1 * b m₂ = 0 := congrFun hg m₂
    have hg0 : g 0 = 0 :=
      (mul_eq_zero.mp (show (a m₁ * b m₂ - a m₂ * b m₁) * g 0 = 0 by
        linear_combination b m₂ * he1 - b m₁ * he2)).resolve_left hdet'
    have hg1 : g 1 = 0 :=
      (mul_eq_zero.mp (show (a m₁ * b m₂ - a m₂ * b m₁) * g 1 = 0 by
        linear_combination a m₁ * he2 - a m₂ * he1)).resolve_left hdet'
    intro i; fin_cases i <;> assumption
  let pa : Fin 5 → MvPolynomial GlobalO1LevelIdeal.Edge5 K :=
    fun j ↦ ∑ m : Fin 4, C (a m) * X (GlobalO1LevelIdeal.edge5Of j m)
  let pb : Fin 5 → MvPolynomial GlobalO1LevelIdeal.Edge5 K :=
    fun j ↦ ∑ m : Fin 4, C (b m) * X (GlobalO1LevelIdeal.edge5Of j m)
  have hcoeff (j : Fin 5) (m₀ : Fin 4) :
      (pa j).coeff (Finsupp.single (GlobalO1LevelIdeal.edge5Of j m₀) 1) = a m₀ := by
    show (∑ m : Fin 4, C (a m) * X (GlobalO1LevelIdeal.edge5Of j m)).coeff
      (Finsupp.single (GlobalO1LevelIdeal.edge5Of j m₀) 1) = a m₀
    rw [coeff_sum, Finset.sum_eq_single m₀]
    · simp [coeff_C_mul, coeff_X]
    · intro m _ hm
      have hne' : GlobalO1LevelIdeal.edge5Of j m ≠ GlobalO1LevelIdeal.edge5Of j m₀ :=
        fun h ↦ hm (GlobalO1LevelIdeal.edge5Of_injective_right j h)
      rw [coeff_C_mul, coeff_X]
      simp [Finsupp.single_eq_single_iff, hne']
    · intro h; exact absurd (Finset.mem_univ m₀) h
  have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
    intro j h0
    have ha1 : a m₁ = 0 := by
      have h := hcoeff j m₁
      rw [h0] at h
      simpa using h.symm
    have ha2 : a m₂ = 0 := by
      have h := hcoeff j m₂
      rw [h0] at h
      simpa using h.symm
    exact hdet' (by rw [ha1, ha2]; ring)
  unfold TopPropAt
  refine GlobalO1LevelIdeal.proportional_of_algIndep_cross hpa_ne
    (GlobalO1LevelIdeal.algIndep_w3_order1 ha_sum hb_sum hab_ind) fun u hu ↦ ?_
  have hA_exp (j : Fin 5) : ∃ qA : Polynomial K, qA.eval 0 = eval u (pa j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (GlobalO1LevelIdeal.edge5Of j m))
          (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) = ε ^ 1 * qA.eval ε := by
    obtain ⟨c2, c3, c4, hexp⟩ := GlobalO1LevelIdeal.eval_diag_shift_order1 hAMA hpole.1 x₃
      (fun m ↦ u (GlobalO1LevelIdeal.edge5Of j m))
    refine ⟨Polynomial.C (eval u (pa j)) + Polynomial.C c2 * Polynomial.X +
      Polynomial.C c3 * Polynomial.X ^ 2 + Polynomial.C c4 * Polynomial.X ^ 3, by simp,
      fun ε ↦ ?_⟩
    rw [hexp ε]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pow_one]
    have hpa_eval : eval u (pa j) =
        ∑ m : Fin 4, GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA P x₀ x₁ x₂) m *
          u (GlobalO1LevelIdeal.edge5Of j m) := by
      simp only [pa, a, map_sum, map_mul, eval_C, eval_X]
    rw [hpa_eval]
    ring
  have hB_exp (j : Fin 5) : ∃ qB : Polynomial K, qB.eval 0 = eval u (pb j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (GlobalO1LevelIdeal.edge5Of j m))
          (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) = ε ^ 1 * qB.eval ε := by
    obtain ⟨c2, c3, c4, hexp⟩ := GlobalO1LevelIdeal.eval_diag_shift_order1 hBMA hpole.2 x₃
      (fun m ↦ u (GlobalO1LevelIdeal.edge5Of j m))
    refine ⟨Polynomial.C (eval u (pb j)) + Polynomial.C c2 * Polynomial.X +
      Polynomial.C c3 * Polynomial.X ^ 2 + Polynomial.C c4 * Polynomial.X ^ 3, by simp,
      fun ε ↦ ?_⟩
    rw [hexp ε]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, pow_one]
    have hpb_eval : eval u (pb j) =
        ∑ m : Fin 4, GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB P x₀ x₁ x₂) m *
          u (GlobalO1LevelIdeal.edge5Of j m) := by
      simp only [pb, b, map_sum, map_mul, eval_C, eval_X]
    rw [hpb_eval]
    ring
  exact GlobalO1LevelIdeal.crossPoly4_w3_limit hMA hcross x₀ x₁ x₂ x₃ u 1
    (fun j ↦ eval u (pa j)) (fun j ↦ eval u (pb j)) hu hA_exp hB_exp 4

/-- At a triple with `TopPropAt`, the layer slope and the layer constant term are proportional
along the weight-3 value: `B(x₁,x₂,x₃,c) A(x₁,x₂,x₃,c') = B(x₁,x₂,x₃,c') A(x₁,x₂,x₃,c)`. So the
layered top solve at `(x₁, x₂, x₃, ·)` does not depend on its last argument. -/
theorem allDegB_mul_allDegA_comm_of_topPropAt {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₁ x₂ x₃ : K} (h : TopPropAt P x₁ x₂ x₃) (c c' : K) :
    eval ![x₁, x₂, x₃, c] (allDegB P) * eval ![x₁, x₂, x₃, c'] (allDegA P) =
      eval ![x₁, x₂, x₃, c'] (allDegB P) * eval ![x₁, x₂, x₃, c] (allDegA P) := by
  have hlayer (t z : K) :
      eval (GlobalO1LevelIdeal.topProfile x₁ x₂ x₃ (fun _ ↦ t) z) P =
        eval ![x₁, x₂, x₃, t] (allDegA P) * z + eval ![x₁, x₂, x₃, t] (allDegB P) := by
    rw [GlobalO1LevelIdeal.topProfile_diag, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
    have hcs : ((![x₁, x₂, x₃, t, z] : Fin 5 → K) ∘ Fin.castSucc) = ![x₁, x₂, x₃, t] := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hcs]
    rfl
  have hA (t : K) : eval (fun _ ↦ t) (GlobalO1LevelIdeal.topA P x₁ x₂ x₃) =
      eval ![x₁, x₂, x₃, t] (allDegA P) := by
    have h1 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₁ x₂ x₃ (fun _ ↦ t) 1
    have h0 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₁ x₂ x₃ (fun _ ↦ t) 0
    rw [hlayer t 1] at h1
    rw [hlayer t 0] at h0
    linear_combination h0 - h1
  have hB (t : K) : eval (fun _ ↦ t) (GlobalO1LevelIdeal.topB P x₁ x₂ x₃) =
      eval ![x₁, x₂, x₃, t] (allDegB P) := by
    have h0 := GlobalO1LevelIdeal.eval_topProfile_eq hMA x₁ x₂ x₃ (fun _ ↦ t) 0
    rw [hlayer t 0] at h0
    linear_combination -h0
  have hyw := h (fun _ ↦ c) (fun _ ↦ c')
  rw [hA, hA, hB, hB] at hyw
  exact hyw

end PoleBlowup

section S2PoleSplit

variable {K : Type*} [Field K]

/-- **OPEN residual of S2 (independent pole stratum).** Some pole triple of `Q` has linearly
independent order-1 diagonal derivative vectors at some `x₃`. Then `topB Q x₁ x₂ x₃` and
`topA Q x₁ x₂ x₃` are proportional (`topPropAt_of_poleTriple_of_minor_ne_zero`); this consequence
is part of the hypotheses. -/
def HypWorldIIS2PoleIndep (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    ∀ x₀ x₁ x₂ x₃ : K, PoleTriple Q x₀ x₁ x₂ → TopPropAt Q x₁ x₂ x₃ →
      ∀ m₁ m₂ : Fin 4,
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₁ *
          GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₂ ≠
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₂ *
          GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₁ →
        False

/-- **OPEN residual of S2 (proportional pole stratum).** At every pole triple of `Q` and every
`x₃`, the order-1 diagonal derivative vectors of `topA` and `topB` are proportional. -/
def HypWorldIIS2PoleProp (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, PoleTriple Q x₀ x₁ x₂ → ∀ m₁ m₂ : Fin 4,
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₁ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₂ =
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₂ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₁) →
    False

/-- **Conditional S2, third split.** `HypWorldIIS2` follows from the two pole strata. -/
theorem hypWorldIIS2_of_pole_split [IsAlgClosed K] [CharZero K]
    (hI : HypWorldIIS2PoleIndep K) (hP : HypWorldIIS2PoleProp K) : HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
  have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcross : ∀ i : Fin 5, crossPoly4 (polyFn Q) i 0 = 0 := fun i ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i 0
  by_cases hall : ∀ x₀ x₁ x₂ x₃ : K, PoleTriple Q x₀ x₁ x₂ → ∀ m₁ m₂ : Fin 4,
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₁ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₂ =
      GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topA Q x₀ x₁ x₂) m₂ *
        GlobalO1LevelIdeal.diagTaylor1Vec x₃ (GlobalO1LevelIdeal.topB Q x₀ x₁ x₂) m₁
  · exact hP Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hall
  · push Not at hall
    obtain ⟨x₀, x₁, x₂, x₃, hpole, m₁, m₂, hne⟩ := hall
    exact hI Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 x₀ x₁ x₂ x₃ hpole
      (topPropAt_of_poleTriple_of_minor_ne_zero hC.multiAffine hcross hpole hne) m₁ m₂ hne

end S2PoleSplit

end IntegrableSystems.BHCC.GlobalO1Branch2W2
