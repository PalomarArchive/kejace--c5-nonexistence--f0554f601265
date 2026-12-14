module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.Weight3Jacobian

/-!
# Unconditional All-Degree Exclusion of the Balanced Non-Proportional Regime (Case A1)

For ANY multiaffine polynomial `P : MvPolynomial (Vertex 4) K` of arbitrary degree `d ≤ 16`
over ANY characteristic-zero field `K` satisfying `∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0`
(in particular every `AllDegCandidate P` and `IsBHCCPoly P` — and also their top/bottom
homogeneous parts!) and `layerPoly P = 0`:

1. **`crossPoly4_w3_limit`**: under the 5-cube weight-3 perturbation `a_w(ε) = (x₀, x₁, x₂, x₃ + ε u_{j,k})`,
   whenever `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` have common diagonal vanishing order `r ∈ {1, 2}`
   with leading values `α j ≠ 0` and `β j` on each lower face `j`, setting `z j = -β j / α j` gives
   `eval (z ∘ i.succAbove) (topB P x₁ x₂ x₃) * eval (z ∘ 0.succAbove) (topA P x₁ x₂ x₃) =`
   `eval (z ∘ 0.succAbove) (topB P x₁ x₂ x₃) * eval (z ∘ i.succAbove) (topA P x₁ x₂ x₃)` for all `i`.
2. **`proportional_of_shift4_cross`**: if `G 4 = 0` holds identically in `MvPolynomial (Fin 5) K`
   (deduced from algebraic independence of `z₀, …, z₄`), then four consecutive shifts turn any
   `y : Fin 4 → K` into any `w : Fin 4 → K`, proving `B(y) A(w) = B(w) A(y)` identically!
3. **`diagTaylor1_proportional_of_layerPoly_eq_zero`** (Order-1 Balanced Exclusion):
   at EVERY `(x₀, x₁, x₂, x₃) : Fin 4 → K`, ALL `2 × 2` minors between the order-1 diagonal
   derivative vectors `diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)` and `diagTaylor1Vec x₃ (topB P x₀ x₁ x₂)`
   MUST VANISH IDENTICALLY!
4. **`topAB_proportional_of_orderTwo`** (Order-2 Balanced Exclusion):
   if BOTH `topA` and `topB` have vanishing order 2 on the diagonal (`diagTaylor1Vec = 0`), then
   `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` MUST BE PROPORTIONAL for ALL `(x₀, x₁, x₂)`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section Weight3Perturbation

/-- For a weight-3 initial vertex `w : InitialVertex 4`, extract the unique pair `(p, q)` (`p < q`)
where `w.1 p = false` and `w.1 q = false`. For non-weight-3 vertices, returns a default edge. -/
def edge5OfW3 (w : InitialVertex 4) : Edge5 :=
  if h01 : w.1 0 = false ∧ w.1 1 = false then ⟨(0, 1), by decide⟩
  else if h02 : w.1 0 = false ∧ w.1 2 = false then ⟨(0, 2), by decide⟩
  else if h03 : w.1 0 = false ∧ w.1 3 = false then ⟨(0, 3), by decide⟩
  else if h04 : w.1 0 = false ∧ w.1 4 = false then ⟨(0, 4), by decide⟩
  else if h12 : w.1 1 = false ∧ w.1 2 = false then ⟨(1, 2), by decide⟩
  else if h13 : w.1 1 = false ∧ w.1 3 = false then ⟨(1, 3), by decide⟩
  else if h14 : w.1 1 = false ∧ w.1 4 = false then ⟨(1, 4), by decide⟩
  else if h23 : w.1 2 = false ∧ w.1 3 = false then ⟨(2, 3), by decide⟩
  else if h24 : w.1 2 = false ∧ w.1 4 = false then ⟨(2, 4), by decide⟩
  else ⟨(3, 4), by decide⟩

theorem edge5OfW3_lowerInit_lagW3 (j : Fin 5) (m : Fin 4) :
    edge5OfW3 (lowerInit j (lagW3 m) (lagW3_ne_top4V m)) = edge5Of j m := by
  revert j m; decide

private theorem weight_insertNth_true_eq_succ (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private theorem weight_insertNth_true_eq_four_iff (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = 4 ↔ Cube.weight v = 3 := by
  revert k v; decide

private theorem missCoord_insertNth_true_lagW3 (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private theorem weight_insertNth_true_top4V (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide

/-- The 5-cube weight-3 perturbation initial data:
weights `0, 1, 2` are fixed at `x₀, x₁, x₂`, and weight `3` is `x₃ + ε * u (edge5OfW3 w)`. -/
def w3PerturbInit {K : Type*} [Add K] [Mul K] (x₀ x₁ x₂ x₃ : K) (u : Edge5 → K) (ε : K)
    (w : InitialVertex 4) : K :=
  if Cube.weight w.1 = 0 then x₀
  else if Cube.weight w.1 = 1 then x₁
  else if Cube.weight w.1 = 2 then x₂
  else x₃ + ε * u (edge5OfW3 w)

variable {K : Type*} [Field K]

theorem lower4_w3PerturbInit_of_ne_top
    (x₀ x₁ x₂ x₃ : K) (u : Edge5 → K) (ε : K) (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    lower4 (w3PerturbInit x₀ x₁ x₂ x₃ u ε) j v =
      topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0 v := by
  have hlt := lower4_of_ne_top j hv
  have hw_eq : Cube.weight (Fin.insertNth j false v : Vertex 5) = Cube.weight v :=
    weight_lowerInit j v hv
  simp only [lower4, ext0, hlt, dite_true]
  simp only [w3PerturbInit, hw_eq, topProfile]
  have hle : Cube.weight v ≤ 3 := by
    have := Cube.CountingCompletion.weight_le v
    have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
    omega
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
  rcases hcases with h | h | h | h
  · simp [h]
  · simp [h]
  · simp [h]
  · simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
      show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have hv3 : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h).symm
    have hinit : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) =
        lowerInit j (lagW3 (lagW3Idx v)) (lagW3_ne_top4V _) := by
      apply Subtype.ext; simp [lowerInit, ← hv3]
    rw [hinit, edge5OfW3_lowerInit_lagW3]

/-- Univariate polynomial version of `homog4` over `Polynomial K`. -/
private noncomputable def homog4U (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) : Polynomial K :=
  ∑ S : Finset (Vertex 4), Polynomial.C (Q (boolVec4 S)) *
    ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))

private theorem eval_homog4U (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) (ε : K) :
    (homog4U Q n d).eval ε = homog4 Q (fun v ↦ (n v).eval ε) (fun v ↦ (d v).eval ε) := by
  simp only [homog4U, homog4, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.eval_C]

private theorem homog4_smul_slots (Q : (Vertex 4 → K) → K)
    (s n d : Vertex 4 → K) :
    homog4 Q (fun v ↦ s v * n v) (fun v ↦ s v * d v) =
      (∏ v : Vertex 4, s v) * homog4 Q n d := by
  simp only [homog4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub : ∀ v : Vertex 4, s v * d v - s v * n v = s v * (d v - n v) :=
    fun v ↦ (mul_sub (s v) (d v) (n v)).symm
  simp only [hsub, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm (∏ v ∈ S, s v), Finset.prod_mul_prod_compl S s, mul_left_comm]

/-- **Exact `ε → 0` weight-3 perturbation limit of `crossPoly4 = 0`**:
For ANY multiaffine `P` over an infinite field `K` with `∀ i, crossPoly4 (polyFn P) i 0 = 0`,
if at `(x₀, x₁, x₂, x₃)` and `u : Edge5 → K`, both `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂`
have vanishing order `r` along `y_m = x₃ + ε u_{edge5Of j m}` with leading values `α j ≠ 0`
and `β j`, then `z j := -β j / α j` satisfies the upper-face cross-equation for `topA, topB`
at `(x₁, x₂, x₃)`! -/
theorem crossPoly4_w3_limit [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (x₀ x₁ x₂ x₃ : K) (u : Edge5 → K) (r : ℕ) (α β : Fin 5 → K) (hα : ∀ j, α j ≠ 0)
    (hA_exp : ∀ j : Fin 5, ∃ qA : Polynomial K, qA.eval 0 = α j ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) =
        ε ^ r * qA.eval ε)
    (hB_exp : ∀ j : Fin 5, ∃ qB : Polynomial K, qB.eval 0 = β j ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P x₀ x₁ x₂) =
        ε ^ r * qB.eval ε)
    (i : Fin 5) :
    let z : Fin 5 → K := fun j ↦ -β j / α j
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z ((0 : Fin 5).succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z ((0 : Fin 5).succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  classical
  dsimp only
  set Q := polyFn P
  have hQ : MultiAffine4 Q := multiAffine4_polyFn hMA
  choose qA hqA0 hqA_ev using hA_exp
  choose qB hqB0 hqB_ev using hB_exp
  -- Slot scaling: `X^r` on the 4 weight-3 slots, `1` elsewhere!
  let slotS : Vertex 4 → Polynomial K := fun v ↦
    if Cube.weight v = 3 then Polynomial.X ^ r else 1
  -- Divided numerator/denominator slots for upper face `k : Fin 5`
  let uNQ (c : Polynomial K) (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if hw : Cube.weight (Fin.insertNth k true v) < 4 then
      let w : InitialVertex 4 := ⟨Fin.insertNth k true v, hw⟩
      if Cube.weight w.1 = 0 then Polynomial.C x₀
      else if Cube.weight w.1 = 1 then Polynomial.C x₁
      else if Cube.weight w.1 = 2 then Polynomial.C x₂
      else Polynomial.C x₃ + Polynomial.C (u (edge5OfW3 w)) * Polynomial.X
    else if Cube.weight (Fin.insertNth k true v) = 4 then
      -qB (missCoord (Fin.insertNth k true v))
    else c
  let uDQ (c : Polynomial K) (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if Cube.weight (Fin.insertNth k true v) < 4 then 1
    else if Cube.weight (Fin.insertNth k true v) = 4 then
      qA (missCoord (Fin.insertNth k true v))
    else c
  let ubQ (k : Fin 5) : Polynomial K := homog4U Q (uNQ 0 k) (uDQ 1 k)
  let uaQ (k : Fin 5) : Polynomial K := homog4U Q (uNQ 1 k) (uDQ 0 k)
  let crossQ : Polynomial K := ubQ i * uaQ 0 - ubQ 0 * uaQ i
  -- Check lowerA4 and lowerB4 evaluations at `w3PerturbInit ... ε`
  have hlb_ev (j : Fin 5) (ε : K) :
      eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (lowerB4 Q j) = ε ^ r * (qB j).eval ε := by
    rw [eval_lowerB4 hQ]
    have hprof : lower4 (w3PerturbInit x₀ x₁ x₂ x₃ u ε) j =
        topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
          revert j; decide
        simp [lower4, ext0, hw4, topProfile_top4V]
      · exact lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ u ε j hv
    rw [hprof]
    change eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P = _
    rw [← eval_topB, hqB_ev j ε]
  have hla_ev (j : Fin 5) (ε : K) :
      eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (lowerA4 Q j) = ε ^ r * (qA j).eval ε := by
    rw [eval_lowerA4 hQ, slope4]
    have hprof (c : K) : update (lower4 (w3PerturbInit x₀ x₁ x₂ x₃ u ε) j) top4V c =
        topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [topProfile_top4V]
      · rw [update_of_ne hv, lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ u ε j hv]
        have hlt : Cube.weight v < 4 := by
          have := Cube.CountingCompletion.weight_le v
          have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
          omega
        unfold topProfile
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hcases with h | h | h | h <;> simp [h]
    rw [hprof 1, hprof 0]
    change eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 1) P -
      eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P = _
    rw [eval_topProfile_eq hMA, eval_topProfile_eq hMA, one_mul, zero_mul, zero_add, add_sub_cancel_right]
    exact hqA_ev j ε
  -- Relate `upperB4`, `upperA4` at `w3PerturbInit ... ε` to `(ubQ k).eval ε`, `(uaQ k).eval ε`!
  have hslot_w3 := weight_insertNth_true_eq_four_iff
  have huN_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (upperN4 Q (C c) k v) =
        (slotS v).eval ε * (uNQ cP k v).eval ε := by
    simp only [upperN4, slotS, uNQ]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp only [hw3, ↓reduceDIte, hne3, ↓reduceIte, Polynomial.eval_one, one_mul, eval_X, w3PerturbInit]
      split_ifs <;> simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm]
    · have hv3 : Cube.weight v = 3 := (hslot_w3 k v).mp hw4
      simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, hv3, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_neg, map_neg, hlb_ev]
      ring
    · have hw5' : Cube.weight (Fin.insertNth k true v) = 5 := by
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V k
      have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp only [hw5', hne3, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have huD_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (upperD4 Q (C c) k v) =
        (slotS v).eval ε * (uDQ cP k v).eval ε := by
    simp only [upperD4, slotS, uDQ]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp [hw3, hne3]
    · have hv3 : Cube.weight v = 3 := (hslot_w3 k v).mp hw4
      simp only [hw4, lt_irrefl, ↓reduceIte, hv3, Polynomial.eval_pow, Polynomial.eval_X,
        hla_ev]
    · have hw5' : Cube.weight (Fin.insertNth k true v) = 5 := by
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V k
      have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp only [hw5', hne3, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have hub_ev (k : Fin 5) (ε : K) :
      eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (upperB4 Q k) =
        (∏ v : Vertex 4, (slotS v).eval ε) * (ubQ k).eval ε := by
    rw [upperB4, eval_homog4, eval_homog4U, ← homog4_smul_slots Q (fun v ↦ (slotS v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
    · funext v; simpa using huD_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
  have hua_ev (k : Fin 5) (ε : K) :
      eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (upperA4 Q k) =
        (∏ v : Vertex 4, (slotS v).eval ε) * (uaQ k).eval ε := by
    rw [upperA4, eval_homog4, eval_homog4U, ← homog4_smul_slots Q (fun v ↦ (slotS v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
    · funext v; simpa using huD_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
  -- For every `ε ≠ 0`, `crossQ.eval ε = 0`, so `crossQ = 0` (since `K` is infinite), hence `crossQ.eval 0 = 0`!
  have hcrossQ_nz (ε : K) (hε : ε ≠ 0) : crossQ.eval ε = 0 := by
    have hc0 : eval (w3PerturbInit x₀ x₁ x₂ x₃ u ε) (crossPoly4 Q i 0) = 0 := by
      rw [hcross i, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_ev, hua_ev] at hc0
    set S := ∏ v : Vertex 4, (slotS v).eval ε
    have hSne : S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
      dsimp only [slotS]; split_ifs
      · simp [pow_ne_zero r hε]
      · simp
    have hfac : S * S * crossQ.eval ε = 0 := by
      simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination hc0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hSne hSne)
  have hcrossQ0 : crossQ = 0 := by
    by_contra hne
    have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have hsub : ({0}ᶜ : Set K) ⊆ (crossQ.roots.toFinset : Set K) := fun ε hε ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hcrossQ_nz ε hε
    exact hinf ((crossQ.roots.toFinset.finite_toSet).subset hsub)
  -- Evaluate `ubQ k` and `uaQ k` at `ε = 0` using `homog4_scaled`!
  let z : Fin 5 → K := fun j ↦ -β j / α j
  have hscale_ne (k : Fin 5) : (∏ v : Vertex 4, (uDQ 1 k v).eval 0) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    simp only [uDQ]
    split_ifs with h1 h2
    · simp
    · rw [hqA0]; exact hα _
    · simp
  have hubQ0 (k : Fin 5) :
      (ubQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) *
        eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) := by
    rw [eval_homog4U, eval_topB]
    have hsc := homog4_scaled hQ
      (n := fun v ↦ (uNQ 0 k v).eval 0) (d := fun v ↦ (uDQ 1 k v).eval 0)
      (f := topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 0) (by
        intro v
        simp only [uNQ, uDQ]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · have hv_w : Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 :=
            weight_insertNth_true_eq_succ k v
          simp only [hw3, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one]
          have hlt3 : Cube.weight v ≤ 2 := by omega
          have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
          rcases hcases with h | h | h
          · simp [hv_w, h, topProfile]
          · simp [hv_w, h, topProfile]
          · simp [hv_w, h, topProfile]
        · have hv3 : Cube.weight v = 3 := (hslot_w3 k v).mp hw4
          have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
            have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
            conv_lhs => rw [hv_eq]
            exact missCoord_insertNth_true_lagW3 k (lagW3Idx v)
          simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_neg, hqB0, hqA0, hmiss]
          have htop : topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 0 v =
              z (k.succAbove (lagW3Idx v)) := by
            simp [topProfile, hv3]
          rw [htop]
          have hαne := hα (k.succAbove (lagW3Idx v))
          dsimp only [z]
          exact (mul_div_cancel₀ _ hαne).symm
        · have hvT : v = top4V := ((insertNth_eq_top5_iff k true v).mp hw5).2
          subst hvT
          simp [weight_insertNth_true_top4V k, topProfile_top4V])
    exact hsc
  have huaQ0 (k : Fin 5) :
      (uaQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) *
        eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) := by
    -- Notice `eval 0 (uaQ k) = eval 0 (homog4U Q (uNQ 1 k) (uDQ 0 k))`
    -- By linearity of `homog4` in the `top4V` slot:
    -- `homog4 Q n_1 d_0 = homog4 Q (update n_0 top4V 1) (update d_1 top4V 0)`
    -- `= homog4 Q (update n_0 top4V 1) (update d_1 top4V 1) - homog4 Q (update n_0 top4V 0) (update d_1 top4V 1)`!
    have hsplit : (uaQ k).eval 0 =
        homog4 Q (update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
          (fun v ↦ (uDQ 1 k v).eval 0) -
        (ubQ k).eval 0 := by
      rw [eval_homog4U, eval_homog4U]
      have hterm (S : Finset (Vertex 4)) :
          (∏ v ∈ S, (uNQ 1 k v).eval 0) * (∏ v ∈ Sᶜ, ((uDQ 0 k v).eval 0 - (uNQ 1 k v).eval 0)) =
          (∏ v ∈ S, update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1 v) *
            (∏ v ∈ Sᶜ, ((uDQ 1 k v).eval 0 - update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1 v)) -
          (∏ v ∈ S, (uNQ 0 k v).eval 0) *
            (∏ v ∈ Sᶜ, ((uDQ 1 k v).eval 0 - (uNQ 0 k v).eval 0)) := by
        have hne_uN (v : Vertex 4) (hv : v ≠ top4V) : (uNQ 1 k v).eval 0 = (uNQ 0 k v).eval 0 := by
          simp only [uNQ]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · simp [hw3]
          · simp [hw4]
          · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
        have hne_uD (v : Vertex 4) (hv : v ≠ top4V) : (uDQ 0 k v).eval 0 = (uDQ 1 k v).eval 0 := by
          simp only [uDQ]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · simp [hw3]
          · simp [hw4]
          · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hv
        have hT_n1 : (uNQ 1 k top4V).eval 0 = 1 := by
          simp [uNQ, weight_insertNth_true_top4V k]
        have hT_n0 : (uNQ 0 k top4V).eval 0 = 0 := by
          simp [uNQ, weight_insertNth_true_top4V k]
        have hT_d1 : (uDQ 1 k top4V).eval 0 = 1 := by
          simp [uDQ, weight_insertNth_true_top4V k]
        have hT_d0 : (uDQ 0 k top4V).eval 0 = 0 := by
          simp [uDQ, weight_insertNth_true_top4V k]
        by_cases hT : top4V ∈ S
        · have hTc : top4V ∉ Sᶜ := by simp [hT]
          have h1 : (∏ v ∈ S, (uNQ 0 k v).eval 0) = 0 := Finset.prod_eq_zero hT hT_n0
          rw [h1, zero_mul, sub_zero]
          have hpA : (∏ v ∈ S, (uNQ 1 k v).eval 0) =
              ∏ v ∈ S, update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1 v := by
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; simp [hT_n1]
            · simp [hne_uN v hvt, update_of_ne hvt]
          have hpB : (∏ v ∈ Sᶜ, ((uDQ 0 k v).eval 0 - (uNQ 1 k v).eval 0)) =
              ∏ v ∈ Sᶜ, ((uDQ 1 k v).eval 0 - update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1 v) := by
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            have hvt : v ≠ top4V := fun h ↦ hTc (h ▸ hv)
            simp [hne_uN v hvt, hne_uD v hvt, update_of_ne hvt]
          rw [hpA, hpB]
        · have hTc : top4V ∈ Sᶜ := by simp [hT]
          have h2 : (∏ v ∈ Sᶜ, ((uDQ 1 k v).eval 0 - update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1 v)) = 0 :=
            Finset.prod_eq_zero hTc (by simp [hT_d1])
          rw [h2, mul_zero, zero_sub]
          have hfacL := Finset.mul_prod_erase Sᶜ (fun v ↦ (uDQ 0 k v).eval 0 - (uNQ 1 k v).eval 0) hTc
          have hfacR := Finset.mul_prod_erase Sᶜ (fun v ↦ (uDQ 1 k v).eval 0 - (uNQ 0 k v).eval 0) hTc
          rw [← hfacL, ← hfacR, hT_d0, hT_n1, hT_d1, hT_n0]
          have hp1 : (∏ v ∈ S, (uNQ 1 k v).eval 0) = ∏ v ∈ S, (uNQ 0 k v).eval 0 :=
            Finset.prod_congr rfl fun v hv ↦ hne_uN v (fun h ↦ hT (h ▸ hv))
          have hp2 : (∏ v ∈ Sᶜ.erase top4V, ((uDQ 0 k v).eval 0 - (uNQ 1 k v).eval 0)) =
              ∏ v ∈ Sᶜ.erase top4V, ((uDQ 1 k v).eval 0 - (uNQ 0 k v).eval 0) :=
            Finset.prod_congr rfl fun v hv ↦ by
              have hvt : v ≠ top4V := (Finset.mem_erase.mp hv).1
              rw [hne_uN v hvt, hne_uD v hvt]
          rw [hp1, hp2]; ring
      simp only [homog4, hterm, mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hubQ0 k]
    have hsc1 := homog4_scaled hQ
      (n := update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
      (d := fun v ↦ (uDQ 1 k v).eval 0)
      (f := topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 1) (by
        intro v
        by_cases hvt : v = top4V
        · subst hvt
          simp [uDQ, weight_insertNth_true_top4V k, topProfile_top4V]
        · rw [update_of_ne hvt]
          simp only [uNQ, uDQ]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · have hv_w : Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 :=
              weight_insertNth_true_eq_succ k v
            simp only [hw3, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one]
            have hlt3 : Cube.weight v ≤ 2 := by omega
            have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
            rcases hcases with h | h | h
            · simp [hv_w, h, topProfile]
            · simp [hv_w, h, topProfile]
            · simp [hv_w, h, topProfile]
          · have hv3 : Cube.weight v = 3 := (hslot_w3 k v).mp hw4
            have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
              have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
              conv_lhs => rw [hv_eq]
              exact missCoord_insertNth_true_lagW3 k (lagW3Idx v)
            simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_neg, hqB0, hqA0, hmiss]
            have htop : topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 1 v =
                z (k.succAbove (lagW3Idx v)) := by simp [topProfile, hv3]
            rw [htop]
            have hαne := hα (k.succAbove (lagW3Idx v))
            dsimp only [z]
            exact (mul_div_cancel₀ _ hαne).symm
          · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hvt)
    rw [hsc1]
    change (∏ v : Vertex 4, (uDQ 1 k v).eval 0) * eval (topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 1) P - _ = _
    rw [eval_topProfile_eq hMA, one_mul]
    ring
  have h0 := congrArg (Polynomial.eval 0) hcrossQ0
  simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hubQ0, huaQ0] at h0
  have hfac : (∏ v : Vertex 4, (uDQ 1 i v).eval 0) * (∏ v : Vertex 4, (uDQ 1 0 v).eval 0) *
      (eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) (topA P x₁ x₂ x₃) -
       eval (fun m ↦ z ((0 : Fin 5).succAbove m)) (topB P x₁ x₂ x₃) *
        eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃)) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne i) (hscale_ne 0)))

end Weight3Perturbation

/-! ## Four-step shift proportionality from algebraic independence -/

section Shift4Proportionality

/-- Right-shift insertion on `Fin 4 → K`: `(t, y 0, y 1, y 2)`. -/
def shift4 {K : Type*} (t : K) (y : Fin 4 → K) : Fin 4 → K := ![t, y 0, y 1, y 2]

/-- Four consecutive `shift4` applications turn ANY `y` into ANY `w`! -/
theorem shift4_four {K : Type*} (y w : Fin 4 → K) :
    shift4 (w 0) (shift4 (w 1) (shift4 (w 2) (shift4 (w 3) y))) = w := by
  funext m; fin_cases m <;> rfl

variable {K : Type*} [Field K]

/-- If `rename 4.succAbove B * rename 0.succAbove A = rename 0.succAbove B * rename 4.succAbove A`
in `MvPolynomial (Fin 5) K` over an infinite field `K`, then `eval y B * eval w A = eval w B * eval y A`
for ALL `y, w : Fin 4 → K`! -/
theorem proportional_of_shift4_cross [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hcross4 : rename (4 : Fin 5).succAbove B * rename (0 : Fin 5).succAbove A =
      rename (0 : Fin 5).succAbove B * rename (4 : Fin 5).succAbove A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  by_cases hA0 : A = 0
  · subst hA0; simp
  have hstep (t : K) (y : Fin 4 → K) :
      eval (shift4 t y) B * eval y A = eval y B * eval (shift4 t y) A := by
    have hev := congrArg (MvPolynomial.eval ![t, y 0, y 1, y 2, y 3]) hcross4
    simp only [map_mul, eval_rename] at hev
    have h0 : (![t, y 0, y 1, y 2, y 3] ∘ (0 : Fin 5).succAbove) = y := by
      funext m; fin_cases m <;> rfl
    have h4 : (![t, y 0, y 1, y 2, y 3] ∘ (4 : Fin 5).succAbove) = shift4 t y := by
      funext m; fin_cases m <;> rfl
    rw [h0, h4] at hev
    exact hev
  -- Build polynomial on `Fin 4 ⊕ Fin 4` (variables `(y, w)`) whose evaluation is `B(y)A(w) - B(w)A(y)`!
  let f1 : Fin 4 → Fin 4 ⊕ Fin 4 := ![Sum.inr 3, Sum.inl 0, Sum.inl 1, Sum.inl 2]
  let f2 : Fin 4 → Fin 4 ⊕ Fin 4 := ![Sum.inr 2, Sum.inr 3, Sum.inl 0, Sum.inl 1]
  let f3 : Fin 4 → Fin 4 ⊕ Fin 4 := ![Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inl 0]
  let guard : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
    rename f1 A * rename f2 A * rename f3 A
  have hren_ne (f : Fin 4 → Fin 4 ⊕ Fin 4) (hf : Function.Injective f) :
      rename f A ≠ 0 := by
    intro h0
    apply hA0
    exact MvPolynomial.rename_injective f hf (by simpa using h0)
  have hguard_ne : guard ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
    · exact hren_ne f1 (by intro a b h; revert a b h; decide)
    · exact hren_ne f2 (by intro a b h; revert a b h; decide)
    · exact hren_ne f3 (by intro a b h; revert a b h; decide)
  let diffPoly : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
    rename Sum.inl B * rename Sum.inr A - rename Sum.inr B * rename Sum.inl A
  have hdiff0 : diffPoly = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard_ne fun p hp ↦ ?_
    let y : Fin 4 → K := fun m ↦ p (Sum.inl m)
    let w : Fin 4 → K := fun m ↦ p (Sum.inr m)
    set y1 := shift4 (w 3) y
    set y2 := shift4 (w 2) y1
    set y3 := shift4 (w 1) y2
    have hy4 : shift4 (w 0) y3 = w := shift4_four y w
    have hs1 : eval p (rename f1 A) = eval y1 A := by
      rw [eval_rename]; congr 2; funext m; fin_cases m <;> rfl
    have hs2 : eval p (rename f2 A) = eval y2 A := by
      rw [eval_rename]; congr 2; funext m; fin_cases m <;> rfl
    have hs3 : eval p (rename f3 A) = eval y3 A := by
      rw [eval_rename]; congr 2; funext m; fin_cases m <;> rfl
    simp only [guard, map_mul, hs1, hs2, hs3] at hp
    have hA1 : eval y1 A ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have hA2 : eval y2 A ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have hA3 : eval y3 A ≠ 0 := right_ne_zero_of_mul hp
    have he1 := hstep (w 3) y
    have he2 := hstep (w 2) y1
    have he3 := hstep (w 1) y2
    have he4 := hstep (w 0) y3
    rw [hy4] at he4
    have hprod : (eval y1 A * eval y2 A * eval y3 A) * (eval y B * eval w A - eval w B * eval y A) = 0 := by
      linear_combination
        -(eval y2 A * eval y3 A * eval w A) * he1
        - (eval y A * eval y3 A * eval w A) * he2
        - (eval y A * eval y1 A * eval w A) * he3
        - (eval y A * eval y1 A * eval y2 A) * he4
    have hres := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hA1 hA2) hA3)
    change eval (p ∘ Sum.inl) B * eval (p ∘ Sum.inr) A - eval (p ∘ Sum.inr) B * eval (p ∘ Sum.inl) A = 0 at hres
    simpa only [diffPoly, map_sub, map_mul, eval_rename] using hres
  intro y w
  have hev := congrArg (MvPolynomial.eval (Sum.elim y w)) hdiff0
  simp only [diffPoly, map_sub, map_mul, eval_rename, map_zero] at hev
  have hl : (Sum.elim y w ∘ Sum.inl) = y := funext fun _ ↦ rfl
  have hr : (Sum.elim y w ∘ Sum.inr) = w := funext fun _ ↦ rfl
  rw [hl, hr] at hev
  exact sub_eq_zero.mp hev

/-- Lifting pointwise cross-vanishing on the Zariski open set `∏ j, pa j ≠ 0` to `G 4 = 0` via
algebraic independence in `FractionRing (MvPolynomial Edge5 K)`. -/
theorem proportional_of_algIndep_cross [Infinite K] {A B : MvPolynomial (Fin 4) K}
    {pa pb : Fin 5 → MvPolynomial Edge5 K} (hpa : ∀ j, pa j ≠ 0)
    (hind : Function.Injective
      (aeval (fun j : Fin 5 ↦
        -(algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K)) (pb j)) /
          algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K)) (pa j)) :
        MvPolynomial (Fin 5) K →ₐ[K] FractionRing (MvPolynomial Edge5 K)))
    (hcross : ∀ u : Edge5 → K, (∀ j, eval u (pa j) ≠ 0) →
      let z : Fin 5 → K := fun j ↦ -eval u (pb j) / eval u (pa j)
      eval (fun m ↦ z ((4 : Fin 5).succAbove m)) B *
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) A =
      eval (fun m ↦ z ((0 : Fin 5).succAbove m)) B *
        eval (fun m ↦ z ((4 : Fin 5).succAbove m)) A) :
    ∀ y w : Fin 4 → K, eval y B * eval w A = eval w B * eval y A := by
  classical
  let G : MvPolynomial (Fin 5) K :=
    rename (4 : Fin 5).succAbove B * rename (0 : Fin 5).succAbove A -
    rename (0 : Fin 5).succAbove B * rename (4 : Fin 5).succAbove A
  apply proportional_of_shift4_cross
  apply sub_eq_zero.mp
  apply (injective_iff_map_eq_zero _).mp hind
  -- Clear denominators of `aeval z G` by `∏ j, pa j ^ D`!
  set D := G.totalDegree
  let cleared : MvPolynomial Edge5 K :=
    ∑ m ∈ G.support, C (G.coeff m) * ∏ j : Fin 5, ((-pb j) ^ m j * pa j ^ (D - m j))
  have hmj_le (m : Fin 5 →₀ ℕ) (hm : m ∈ G.support) (j : Fin 5) : m j ≤ D := by
    by_cases h0 : m j = 0
    · omega
    · exact (Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)).trans (le_totalDegree hm)
  have hcleared_zero : cleared = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := ∏ j : Fin 5, pa j) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa j) fun u hu ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hu
    have hune : ∀ j : Fin 5, eval u (pa j) ≠ 0 := fun j ↦ hu j (Finset.mem_univ j)
    let z : Fin 5 → K := fun j ↦ -eval u (pb j) / eval u (pa j)
    have hGz : eval z G = 0 := by
      simp only [G, map_sub, map_mul, eval_rename]
      exact sub_eq_zero.mpr (hcross u hune)
    have hfac : eval u cleared = (∏ j : Fin 5, eval u (pa j) ^ D) * eval z G := by
      simp only [cleared, map_sum, map_mul, eval_C, map_prod, map_pow, map_neg]
      conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod_eq : (∏ j : Fin 5, eval u (pa j) ^ D) * (∏ j : Fin 5, z j ^ m j) =
          ∏ j : Fin 5, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hmj := hmj_le m hm j
        have hpow_split : eval u (pa j) ^ D = eval u (pa j) ^ m j * eval u (pa j) ^ (D - m j) := by
          rw [← pow_add, Nat.add_sub_cancel' hmj]
        have hpa_ne : eval u (pa j) ^ m j ≠ 0 := pow_ne_zero _ (hune j)
        dsimp only [z]
        rw [div_pow, hpow_split]
        field_simp [hpa_ne]
      calc G.coeff m * ∏ j : Fin 5, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j))
          = G.coeff m * ((∏ j : Fin 5, eval u (pa j) ^ D) * ∏ j : Fin 5, z j ^ m j) := by rw [hprod_eq]
        _ = (∏ j : Fin 5, eval u (pa j) ^ D) * (G.coeff m * ∏ j : Fin 5, z j ^ m j) := by ring
    rw [hfac, hGz, mul_zero]
  let ι := algebraMap (MvPolynomial Edge5 K) (FractionRing (MvPolynomial Edge5 K))
  let zF : Fin 5 → FractionRing (MvPolynomial Edge5 K) := fun j ↦ -(ι (pb j)) / ι (pa j)
  have hι_ne : ∀ j : Fin 5, ι (pa j) ≠ 0 := fun j h0 ↦
    hpa j (IsFractionRing.injective _ _ (by rw [h0, map_zero]))
  have hfacF : ι cleared = (∏ j : Fin 5, ι (pa j) ^ D) * aeval zF G := by
    simp only [cleared, map_sum, map_mul, map_prod, map_pow, map_neg]
    conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hprod_eq : (∏ j : Fin 5, ι (pa j) ^ D) * (∏ j : Fin 5, zF j ^ m j) =
        ∏ j : Fin 5, ((-ι (pb j)) ^ m j * ι (pa j) ^ (D - m j)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hmj := hmj_le m hm j
      have hpow_split : ι (pa j) ^ D = ι (pa j) ^ m j * ι (pa j) ^ (D - m j) := by
        rw [← pow_add, Nat.add_sub_cancel' hmj]
      have hpa_ne : ι (pa j) ^ m j ≠ 0 := pow_ne_zero _ (hι_ne j)
      dsimp only [zF]
      rw [div_pow, hpow_split]
      field_simp [hpa_ne]
    change algebraMap K _ (G.coeff m) * _ = _
    calc algebraMap K _ (G.coeff m) * ∏ j : Fin 5, ((-ι (pb j)) ^ m j * ι (pa j) ^ (D - m j))
        = algebraMap K _ (G.coeff m) * ((∏ j : Fin 5, ι (pa j) ^ D) * ∏ j : Fin 5, zF j ^ m j) := by
          rw [hprod_eq]
      _ = (∏ j : Fin 5, ι (pa j) ^ D) * (algebraMap K _ (G.coeff m) * ∏ j : Fin 5, zF j ^ m j) := by
          ring
  rw [hcleared_zero, map_zero] at hfacF
  exact (mul_eq_zero.mp hfacF.symm).resolve_left
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero D (hι_ne j))

end Shift4Proportionality

/-! ## Main Unconditional All-Degree Exclusion Theorems (Order 1 and Order 2) -/

section MainBalancedExclusion

variable {K : Type*} [Field K] [CharZero K]

/-- **All-Degree Order-1 Balanced Exclusion Theorem (`d ≤ 16`)**:
For ANY multiaffine polynomial `P : MvPolynomial (Vertex 4) K` over ANY characteristic-zero
field `K` satisfying `∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0` (in particular EVERY
`AllDegCandidate P`, EVERY `IsBHCCPoly P`, and their top/bottom homogeneous parts!) and
`layerPoly P = 0`, the first-order diagonal derivative vectors of `topA` and `topB` MUST BE
**PROPORTIONAL** at EVERY `(x₀, x₁, x₂, x₃) ∈ K⁴` (every `2 × 2` minor vanishes identically)! -/
theorem diagTaylor1_proportional_of_layerPoly_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hL : layerPoly P = 0) (x₀ x₁ x₂ x₃ : K) (m₁ m₂ : Fin 4) :
    diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₂ =
    diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m₁ := by
  by_contra hne
  -- The `2 × 2` minor polynomial `M ∈ K[Fin 4]` is nonzero at `x* = ![x₀, x₁, x₂, x₃]`!
  let M : MvPolynomial (Fin 4) K :=
    topADiagDerivPoly P m₁ * topBDiagDerivPoly P m₂ -
    topADiagDerivPoly P m₂ * topBDiagDerivPoly P m₁
  have hM_ne : M ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂, x₃]) h0
    simp only [M, map_sub, map_mul, eval_topADiagDerivPoly, eval_topBDiagDerivPoly, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons] at hev
    exact hne (sub_eq_zero.mp hev)
  -- At every `x : Fin 4 → K` with `eval x M ≠ 0`, `topB P (x 1) (x 2) (x 3)` and
  -- `topA P (x 1) (x 2) (x 3)` are proportional!
  have hprop_on (x : Fin 4 → K) (hx : eval x M ≠ 0) :
      ∀ y w : Fin 4 → K,
        eval y (topB P (x 1) (x 2) (x 3)) * eval w (topA P (x 1) (x 2) (x 3)) =
        eval w (topB P (x 1) (x 2) (x 3)) * eval y (topA P (x 1) (x 2) (x 3)) := by
    let a : Fin 4 → K := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
    let b : Fin 4 → K := diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2))
    have hdet : a m₁ * b m₂ - a m₂ * b m₁ ≠ 0 := by
      simpa [M, a, b, eval_topADiagDerivPoly, eval_topBDiagDerivPoly] using hx
    have ha_sum : ∑ m : Fin 4, a m = 0 :=
      diagTaylor1Vec_sum_eq_zero (isMultiAffine_topA hMA _ _ _) (eval_diag_topA_eq_zero hMA hL _ _ _) (x 3)
    have hb_sum : ∑ m : Fin 4, b m = 0 :=
      diagTaylor1Vec_sum_eq_zero (isMultiAffine_topB hMA _ _ _) (eval_diag_topB_eq_zero hMA hL _ _ _) (x 3)
    have hab_ind : LinearIndependent K ![a, b] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have he1 : g 0 * a m₁ + g 1 * b m₁ = 0 := congrFun hg m₁
      have he2 : g 0 * a m₂ + g 1 * b m₂ = 0 := congrFun hg m₂
      have hg0 : g 0 = 0 :=
        (mul_eq_zero.mp (show (a m₁ * b m₂ - a m₂ * b m₁) * g 0 = 0 by
          linear_combination b m₂ * he1 - b m₁ * he2)).resolve_left hdet
      have hg1 : g 1 = 0 :=
        (mul_eq_zero.mp (show (a m₁ * b m₂ - a m₂ * b m₁) * g 1 = 0 by
          linear_combination a m₁ * he2 - a m₂ * he1)).resolve_left hdet
      intro i; fin_cases i <;> assumption
    let pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ ∑ m : Fin 4, C (a m) * X (edge5Of j m)
    let pb : Fin 5 → MvPolynomial Edge5 K := fun j ↦ ∑ m : Fin 4, C (b m) * X (edge5Of j m)
    have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
      intro j h0
      have ha1 : a m₁ = 0 := by
        have hc := congrArg (fun p : MvPolynomial Edge5 K ↦ p.coeff (Finsupp.single (edge5Of j m₁) 1)) h0
        rw [coeff_sum] at hc
        rw [Finset.sum_eq_single m₁] at hc
        · simpa [coeff_C_mul, coeff_X] using hc
        · intro m _ hm
          have hne' : edge5Of j m ≠ edge5Of j m₁ := fun h ↦ hm (edge5Of_injective_right j h)
          rw [coeff_C_mul, coeff_X]
          simp [Finsupp.single_eq_single_iff, hne']
        · intro h; exact absurd (Finset.mem_univ m₁) h
      have ha2 : a m₂ = 0 := by
        have hc := congrArg (fun p : MvPolynomial Edge5 K ↦ p.coeff (Finsupp.single (edge5Of j m₂) 1)) h0
        rw [coeff_sum] at hc
        rw [Finset.sum_eq_single m₂] at hc
        · simpa [coeff_C_mul, coeff_X] using hc
        · intro m _ hm
          have hne' : edge5Of j m ≠ edge5Of j m₂ := fun h ↦ hm (edge5Of_injective_right j h)
          rw [coeff_C_mul, coeff_X]
          simp [Finsupp.single_eq_single_iff, hne']
        · intro h; exact absurd (Finset.mem_univ m₂) h
      exact hdet (by rw [ha1, ha2]; ring)
    refine proportional_of_algIndep_cross hpa_ne (algIndep_w3_order1 ha_sum hb_sum hab_ind)
      fun u hu ↦ ?_
    have hA_exp (j : Fin 5) : ∃ qA : Polynomial K, qA.eval 0 = eval u (pa j) ∧
        ∀ ε : K, eval (fun m ↦ x 3 + ε * u (edge5Of j m)) (topA P (x 0) (x 1) (x 2)) =
          ε ^ 1 * qA.eval ε := by
      obtain ⟨c2, c3, c4, hexp⟩ := eval_diag_shift_order1 (isMultiAffine_topA hMA (x 0) (x 1) (x 2))
        (eval_diag_topA_eq_zero hMA hL (x 0) (x 1) (x 2)) (x 3) (fun m ↦ u (edge5Of j m))
      refine ⟨Polynomial.C (eval u (pa j)) + Polynomial.C c2 * Polynomial.X +
        Polynomial.C c3 * Polynomial.X ^ 2 + Polynomial.C c4 * Polynomial.X ^ 3, by simp, fun ε ↦ ?_⟩
      rw [hexp ε]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_one]
      have hpa_eval : eval u (pa j) = ∑ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m * u (edge5Of j m) := by
        simp only [pa, a, map_sum, map_mul, eval_C, eval_X]
      rw [hpa_eval]
      ring
    have hB_exp (j : Fin 5) : ∃ qB : Polynomial K, qB.eval 0 = eval u (pb j) ∧
        ∀ ε : K, eval (fun m ↦ x 3 + ε * u (edge5Of j m)) (topB P (x 0) (x 1) (x 2)) =
          ε ^ 1 * qB.eval ε := by
      obtain ⟨c2, c3, c4, hexp⟩ := eval_diag_shift_order1 (isMultiAffine_topB hMA (x 0) (x 1) (x 2))
        (eval_diag_topB_eq_zero hMA hL (x 0) (x 1) (x 2)) (x 3) (fun m ↦ u (edge5Of j m))
      refine ⟨Polynomial.C (eval u (pb j)) + Polynomial.C c2 * Polynomial.X +
        Polynomial.C c3 * Polynomial.X ^ 2 + Polynomial.C c4 * Polynomial.X ^ 3, by simp, fun ε ↦ ?_⟩
      rw [hexp ε]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, pow_one]
      have hpb_eval : eval u (pb j) = ∑ m : Fin 4, diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m * u (edge5Of j m) := by
        simp only [pb, b, map_sum, map_mul, eval_C, eval_X]
      rw [hpb_eval]
      ring
    exact crossPoly4_w3_limit hMA hcross (x 0) (x 1) (x 2) (x 3) u 1
      (fun j ↦ eval u (pa j)) (fun j ↦ eval u (pb j)) hu hA_exp hB_exp 4
  -- Since `{x | eval x M ≠ 0}` is Zariski dense in `K^4`, proportionality holds for ALL `(x₁, x₂, x₃)`!
  have hprop_all (y w : Fin 4 → K) :
      eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
      eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂) := by
    let H : MvPolynomial (Fin 4) K :=
      aeval (Sum.elim (fun j : Fin 3 ↦ X j.succ) (fun m ↦ C (y m))) (topBPoly P) *
      aeval (Sum.elim (fun j : Fin 3 ↦ X j.succ) (fun m ↦ C (w m))) (topAPoly P) -
      aeval (Sum.elim (fun j : Fin 3 ↦ X j.succ) (fun m ↦ C (w m))) (topBPoly P) *
      aeval (Sum.elim (fun j : Fin 3 ↦ X j.succ) (fun m ↦ C (y m))) (topAPoly P)
    have hHev (x : Fin 4 → K) :
        eval x H = eval y (topB P (x 1) (x 2) (x 3)) * eval w (topA P (x 1) (x 2) (x 3)) -
          eval w (topB P (x 1) (x 2) (x 3)) * eval y (topA P (x 1) (x 2) (x 3)) := by
      simp only [H, map_sub, map_mul, eval_aeval_eq]
      have hsub (z : Fin 4 → K) :
          (fun i : Fin 3 ⊕ Fin 4 ↦ eval x (Sum.elim (fun j : Fin 3 ↦ X j.succ) (fun m ↦ C (z m)) i)) =
            Sum.elim ![x 1, x 2, x 3] z := by
        funext i; cases i with
        | inl j => fin_cases j <;> simp
        | inr m => simp
      rw [hsub y, hsub w, eval_topBPoly, eval_topAPoly, eval_topBPoly, eval_topAPoly]
      rfl
    have hH0 : H = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hM_ne fun x hx ↦ by
      rw [hHev x]; exact sub_eq_zero.mpr (hprop_on x hx y w)
    have h0 := congrArg (MvPolynomial.eval ![0, x₀, x₁, x₂]) hH0
    rw [hHev, map_zero] at h0
    exact sub_eq_zero.mp h0
  -- Differentiate `hprop_all` at `(x₃, x₃, x₃, x₃)` via `y = x₃ + ε e_{m₁}`, `w = x₃ + ε e_{m₂}`!
  have h1 := hprop_all (update (fun _ ↦ x₃) m₁ (x₃ + 1)) (update (fun _ ↦ x₃) m₂ (x₃ + 1))
  -- Use `eval_pderiv_of_multiaffine`! For multiaffine `F` with `F(x₃,...,x₃) = 0`:
  -- `F(update (fun _ ↦ x₃) m (x₃ + 1)) = F(x₃,...,x₃) + 1 * ∂_m F(x₃,...,x₃) = diagTaylor1Vec x₃ F m`!
  have hstep1 (F : MvPolynomial (Fin 4) K) (hFMA : ∀ m, F.degreeOf m ≤ 1)
      (hF0 : eval (fun _ ↦ x₃) F = 0) (m : Fin 4) :
      eval (update (fun _ ↦ x₃) m (x₃ + 1)) F = diagTaylor1Vec x₃ F m := by
    have ha := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) (x₃ + 1)
    have hb := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) x₃
    have hupd : update (fun _ : Fin 4 ↦ x₃) m x₃ = fun _ ↦ x₃ := by
      funext k; by_cases hk : k = m <;> simp [hk]
    rw [hupd, hF0] at hb
    unfold diagTaylor1Vec
    linear_combination ha - hb
  rw [hstep1 _ (isMultiAffine_topB hMA _ _ _) (eval_diag_topB_eq_zero hMA hL _ _ _ x₃) m₁,
      hstep1 _ (isMultiAffine_topA hMA _ _ _) (eval_diag_topA_eq_zero hMA hL _ _ _ x₃) m₂,
      hstep1 _ (isMultiAffine_topB hMA _ _ _) (eval_diag_topB_eq_zero hMA hL _ _ _ x₃) m₂,
      hstep1 _ (isMultiAffine_topA hMA _ _ _) (eval_diag_topA_eq_zero hMA hL _ _ _ x₃) m₁] at h1
  exact hne (by linear_combination -h1)

/-- **All-Degree Order-2 Balanced Exclusion Theorem (`d ≤ 16`)**:
For ANY multiaffine polynomial `P : MvPolynomial (Vertex 4) K` over ANY characteristic-zero
field `K` satisfying `∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0` and `layerPoly P = 0`:
if BOTH `topA` and `topB` vanish to order 2 along the diagonal (`diagTaylor1Vec = 0` everywhere),
then `topA P x₀ x₁ x₂` and `topB P x₀ x₁ x₂` MUST BE **PROPORTIONAL** for ALL `(x₀, x₁, x₂) ∈ K³`! -/
theorem topAB_proportional_of_orderTwo {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (hL : layerPoly P = 0)
    (hA1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m = 0)
    (hB1 : ∀ (x₀ x₁ x₂ x₃ : K) (m : Fin 4), diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0) :
    ∀ (x₀ x₁ x₂ : K) (y w : Fin 4 → K),
      eval y (topB P x₀ x₁ x₂) * eval w (topA P x₀ x₁ x₂) =
      eval w (topB P x₀ x₁ x₂) * eval y (topA P x₀ x₁ x₂) := by
  have hA_span (x₀ x₁ x₂ : K) :
      topA P x₀ x₁ x₂ =
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topA P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topA hMA x₀ x₁ x₂)
      (eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂) (hA1 x₀ x₁ x₂)
  have hB_span (x₀ x₁ x₂ : K) :
      topB P x₀ x₁ x₂ =
        C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
        C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly :=
    eq_span_b1_b2_of_diagTaylor1_eq_zero (isMultiAffine_topB hMA x₀ x₁ x₂)
      (eval_diag_topB_eq_zero hMA hL x₀ x₁ x₂) (hB1 x₀ x₁ x₂)
  -- Show the `2 × 2` determinant polynomial `D ∈ K[Fin 3]` vanishes identically!
  let D : MvPolynomial (Fin 3) K :=
    topAB1CoeffPoly P * topBB2CoeffPoly P - topAB2CoeffPoly P * topBB1CoeffPoly P
  have hD0 : D = 0 := by
    by_contra hD_ne
    -- Lift `D` to `Fin 4` (depending on `x 0, x 1, x 2`) so we can evaluate at `(x₀, x₁, x₂, x₃)`!
    let D4 : MvPolynomial (Fin 4) K := rename Fin.castSucc D
    have hD4_ne : D4 ≠ 0 := fun h0 ↦
      hD_ne (MvPolynomial.rename_injective Fin.castSucc (Fin.castSucc_injective 3) (by simpa [D4] using h0))
    have hprop_on (x : Fin 4 → K) (hx : eval x D4 ≠ 0) :
        ∀ y w : Fin 4 → K,
          eval y (topB P (x 1) (x 2) (x 3)) * eval w (topA P (x 1) (x 2) (x 3)) =
          eval w (topB P (x 1) (x 2) (x 3)) * eval y (topA P (x 1) (x 2) (x 3)) := by
      set p₁ := (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})
      set p₂ := (topA P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})
      set q₁ := (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})
      set q₂ := (topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})
      have hdet : p₁ * q₂ - p₂ * q₁ ≠ 0 := by
        have hcomp : (x ∘ (Fin.castSucc : Fin 3 → Fin 4)) = ![x 0, x 1, x 2] := by
          funext j; fin_cases j <;> rfl
        simp only [D4, eval_rename, hcomp, D, map_sub, map_mul,
          eval_topAB1CoeffPoly hMA, eval_topAB2CoeffPoly hMA,
          eval_topBB1CoeffPoly hMA, eval_topBB2CoeffPoly hMA,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hx
        exact hx
      let pa : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C p₁ * b1Face j + C p₂ * b2Face j
      let pb : Fin 5 → MvPolynomial Edge5 K := fun j ↦ C q₁ * b1Face j + C q₂ * b2Face j
      have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
        intro j h0
        have hp1 : p₁ = 0 := by
          let u : Edge5 → K := fun e ↦ if e = edge5Of j 1 ∨ e = edge5Of j 3 then 1 else 0
          have hev := congrArg (MvPolynomial.eval u) h0
          rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
            eval_b1Poly, eval_b2Poly] at hev
          have h01 : edge5Of j 0 ≠ edge5Of j 1 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          have h21 : edge5Of j 2 ≠ edge5Of j 1 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          have h23 : edge5Of j 2 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          simp only [u, h01, h03, h21, h23, or_self, ↓reduceIte, true_or, or_true] at hev
          linear_combination hev
        have hp2 : p₂ = 0 := by
          let u : Edge5 → K := fun e ↦ if e = edge5Of j 2 ∨ e = edge5Of j 3 then 1 else 0
          have hev := congrArg (MvPolynomial.eval u) h0
          rw [map_zero, map_add, map_mul, map_mul, eval_C, eval_C, eval_b1Face, eval_b2Face,
            eval_b1Poly, eval_b2Poly] at hev
          have h02 : edge5Of j 0 ≠ edge5Of j 2 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          have h03 : edge5Of j 0 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          have h12 : edge5Of j 1 ≠ edge5Of j 2 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          have h13 : edge5Of j 1 ≠ edge5Of j 3 := fun h ↦ absurd (edge5Of_injective_right j h) (by decide)
          simp only [u, h02, h03, h12, h13, or_self, ↓reduceIte, true_or, or_true] at hev
          linear_combination hev
        exact hdet (by rw [hp1, hp2]; ring)
      refine proportional_of_algIndep_cross hpa_ne (algIndep_w3_order2 hdet) fun u hu ↦ ?_
      have hA_exp (j : Fin 5) : ∃ qA : Polynomial K, qA.eval 0 = eval u (pa j) ∧
          ∀ ε : K, eval (fun m ↦ x 3 + ε * u (edge5Of j m)) (topA P (x 0) (x 1) (x 2)) =
            ε ^ 2 * qA.eval ε := by
        refine ⟨Polynomial.C (eval u (pa j)), by simp, fun ε ↦ ?_⟩
        rw [Polynomial.eval_C, hA_span (x 0) (x 1) (x 2), map_add, map_mul, map_mul, eval_C, eval_C,
          eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
        simp only [pa, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face]
        ring
      have hB_exp (j : Fin 5) : ∃ qB : Polynomial K, qB.eval 0 = eval u (pb j) ∧
          ∀ ε : K, eval (fun m ↦ x 3 + ε * u (edge5Of j m)) (topB P (x 0) (x 1) (x 2)) =
            ε ^ 2 * qB.eval ε := by
        refine ⟨Polynomial.C (eval u (pb j)), by simp, fun ε ↦ ?_⟩
        rw [Polynomial.eval_C, hB_span (x 0) (x 1) (x 2), map_add, map_mul, map_mul, eval_C, eval_C,
          eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
        simp only [pb, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face]
        ring
      exact crossPoly4_w3_limit hMA hcross (x 0) (x 1) (x 2) (x 3) u 2
        (fun j ↦ eval u (pa j)) (fun j ↦ eval u (pb j)) hu hA_exp hB_exp 4
    -- On `{x | eval x D4 ≠ 0}`, `D(x 1, x 2, x 3) = 0`, contradicting `D ≠ 0`!
    let Dshift : MvPolynomial (Fin 4) K := rename Fin.succ D
    have hDshift_zero : Dshift = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD4_ne fun x hx ↦ ?_
      have hcomp : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = ![x 1, x 2, x 3] := by
        funext j; fin_cases j <;> rfl
      simp only [Dshift, eval_rename, hcomp, D, map_sub, map_mul,
        eval_topAB1CoeffPoly hMA, eval_topAB2CoeffPoly hMA,
        eval_topBB1CoeffPoly hMA, eval_topBB2CoeffPoly hMA,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have h1 := hprop_on x hx ![0, 1, 0, 1] ![0, 0, 1, 1]
      rw [hB_span (x 1) (x 2) (x 3), hA_span (x 1) (x 2) (x 3)] at h1
      have h3a : (![0, 1, 0, 1] : Fin 4 → K) 3 = 1 := rfl
      have h3b : (![0, 0, 1, 1] : Fin 4 → K) 3 = 1 := rfl
      simp only [map_add, map_mul, eval_C, eval_b1Poly, eval_b2Poly,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, h3a, h3b] at h1
      linear_combination -h1
    exact hD_ne (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (by simpa [Dshift] using hDshift_zero))
  intro x₀ x₁ x₂ y w
  have hev := congrArg (MvPolynomial.eval ![x₀, x₁, x₂]) hD0
  simp only [D, map_sub, map_mul, map_zero,
    eval_topAB1CoeffPoly hMA, eval_topAB2CoeffPoly hMA,
    eval_topBB1CoeffPoly hMA, eval_topBB2CoeffPoly hMA,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hev
  rw [hB_span x₀ x₁ x₂, hA_span x₀ x₁ x₂]
  simp only [map_add, map_mul, eval_C]
  linear_combination
    -(eval y (b1Poly : MvPolynomial (Fin 4) K) * eval w (b2Poly : MvPolynomial (Fin 4) K) -
      eval w (b1Poly : MvPolynomial (Fin 4) K) * eval y (b2Poly : MvPolynomial (Fin 4) K)) * hev

end MainBalancedExclusion

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
