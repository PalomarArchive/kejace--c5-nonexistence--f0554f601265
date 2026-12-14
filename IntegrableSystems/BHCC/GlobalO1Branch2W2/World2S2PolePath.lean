module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2PoleGeneric

/-!
# World II: blow-up at pole triples along a moving bottom value (lane L7g)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`.

* `crossPoly4_w3_limit_botPath`: the `ε → 0` limit of the cross identity for the initial data
  "bottom `x0f ε`, weight 1 `x₁`, weight 2 `x₂`, weight 3 `x₃ + ε u`". This is
  `GlobalO1LevelIdeal.crossPoly4_w3_limit` with a bottom value that depends on `ε`. The upper
  faces do not contain the bottom vertex, so the proof is the same.
* `crossPoly4_path_limit`: the same limit for an arbitrary polynomial path of the 26 initial data,
  with a vanishing order `r j` for each lower face and the conclusion stated for the limit upper
  profiles `limitUpper4`. Not used in the theorems below.
* `topPropAt_of_poleTriple_of_faceDet_ne_zero`: at a pole triple `(x₀, x₁, x₂)`, let `a`, `b` be
  the order-1 diagonal derivative vectors of `topA`, `topB` at `x₃`, let `α₃`, `β₃` be the
  derivatives of the diagonal values of `topA`, `topB` in the bottom value, and `E = α₃ b − β₃ a`.
  If some `5 × 5` minor of the face matrix `(j, e) ↦ faceVec E j e` is nonzero, then
  `TopPropAt P x₁ x₂ x₃`.

The last statement uses the path `x0f ε = x₀ + ε`: on lower face `j` the slope and the constant
term are `ε (α₃ + a · u⁽ʲ⁾) + O(ε²)` and `ε (β₃ + b · u⁽ʲ⁾) + O(ε²)`. The Jacobian of the five
limit values `−(β₃ + b · u⁽ʲ⁾)/(α₃ + a · u⁽ʲ⁾)` at `u = 0` is the face matrix of `E`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section BotPathLimit

private theorem weight_insertNth_true_eq_succ_pp (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private theorem weight_insertNth_true_eq_four_iff_pp (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = 4 ↔ Cube.weight v = 3 := by
  revert k v; decide

private theorem missCoord_insertNth_true_lagW3_pp (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private theorem weight_insertNth_true_top4V_pp (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide


variable {K : Type*} [Field K]

/-- Univariate polynomial version of `homog4` over `Polynomial K`. -/
private noncomputable def homog4U_pp (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) : Polynomial K :=
  ∑ S : Finset (Vertex 4), Polynomial.C (Q (boolVec4 S)) *
    ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))

private theorem eval_homog4U_pp (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) (ε : K) :
    (homog4U_pp Q n d).eval ε = homog4 Q (fun v ↦ (n v).eval ε) (fun v ↦ (d v).eval ε) := by
  simp only [homog4U_pp, homog4, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.eval_C]

private theorem homog4_smul_slots_pp (Q : (Vertex 4 → K) → K)
    (s n d : Vertex 4 → K) :
    homog4 Q (fun v ↦ s v * n v) (fun v ↦ s v * d v) =
      (∏ v : Vertex 4, s v) * homog4 Q n d := by
  simp only [homog4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub : ∀ v : Vertex 4, s v * d v - s v * n v = s v * (d v - n v) :=
    fun v ↦ (mul_sub (s v) (d v) (n v)).symm
  simp only [hsub, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm (∏ v ∈ S, s v), Finset.prod_mul_prod_compl S s, mul_left_comm]

/-- **`ε → 0` limit of `crossPoly4 = 0` along a moving bottom value.** Let `P` be multiaffine
with vanishing cross polynomials. For the initial data "bottom `x0f ε`, weight 1 `x₁`, weight 2
`x₂`, weight 3 `x₃ + ε u`", suppose that on every lower face `j` the slope
`topA P (x0f ε) x₁ x₂` and the constant term `topB P (x0f ε) x₁ x₂` are `ε ^ r` times polynomials
in `ε` with values `α j ≠ 0` and `β j` at `ε = 0`. Then `z j = -β j / α j` satisfies the
upper-face cross equation for `topA`, `topB` at `(x₁, x₂, x₃)`.

This is `GlobalO1LevelIdeal.crossPoly4_w3_limit` with `x₀` replaced by `x0f ε`; the upper faces do
not contain the bottom vertex. -/
theorem crossPoly4_w3_limit_botPath [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    (x0f : K → K) (x₁ x₂ x₃ : K) (u : Edge5 → K) (r : ℕ) (α β : Fin 5 → K) (hα : ∀ j, α j ≠ 0)
    (hA_exp : ∀ j : Fin 5, ∃ qA : Polynomial K, qA.eval 0 = α j ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P (x0f ε) x₁ x₂) =
        ε ^ r * qA.eval ε)
    (hB_exp : ∀ j : Fin 5, ∃ qB : Polynomial K, qB.eval 0 = β j ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P (x0f ε) x₁ x₂) =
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
      if Cube.weight w.1 = 0 then 0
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
  let ubQ (k : Fin 5) : Polynomial K := homog4U_pp Q (uNQ 0 k) (uDQ 1 k)
  let uaQ (k : Fin 5) : Polynomial K := homog4U_pp Q (uNQ 1 k) (uDQ 0 k)
  let crossQ : Polynomial K := ubQ i * uaQ 0 - ubQ 0 * uaQ i
  -- Check lowerA4 and lowerB4 evaluations at `w3PerturbInit ... ε`
  have hlb_ev (j : Fin 5) (ε : K) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (lowerB4 Q j) = ε ^ r * (qB j).eval ε := by
    rw [eval_lowerB4 hQ]
    have hprof : lower4 (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) j =
        topProfile (x0f ε) x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
          revert j; decide
        simp [lower4, ext0, hw4, topProfile_top4V]
      · exact lower4_w3PerturbInit_of_ne_top (x0f ε) x₁ x₂ x₃ u ε j hv
    rw [hprof]
    change eval (topProfile (x0f ε) x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P = _
    rw [← eval_topB, hqB_ev j ε]
  have hla_ev (j : Fin 5) (ε : K) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (lowerA4 Q j) = ε ^ r * (qA j).eval ε := by
    rw [eval_lowerA4 hQ, slope4]
    have hprof (c : K) : update (lower4 (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) j) top4V c =
        topProfile (x0f ε) x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [topProfile_top4V]
      · rw [update_of_ne hv, lower4_w3PerturbInit_of_ne_top (x0f ε) x₁ x₂ x₃ u ε j hv]
        have hlt : Cube.weight v < 4 := by
          have := Cube.CountingCompletion.weight_le v
          have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
          omega
        unfold topProfile
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hcases with h | h | h | h <;> simp [h]
    rw [hprof 1, hprof 0]
    change eval (topProfile (x0f ε) x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 1) P -
      eval (topProfile (x0f ε) x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P = _
    rw [eval_topProfile_eq hMA, eval_topProfile_eq hMA, one_mul, zero_mul, zero_add, add_sub_cancel_right]
    exact hqA_ev j ε
  -- Relate `upperB4`, `upperA4` at `w3PerturbInit ... ε` to `(ubQ k).eval ε`, `(uaQ k).eval ε`!
  have hslot_w3 := weight_insertNth_true_eq_four_iff_pp
  have huN_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperN4 Q (C c) k v) =
        (slotS v).eval ε * (uNQ cP k v).eval ε := by
    simp only [upperN4, slotS, uNQ]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      have hpos : Cube.weight (Fin.insertNth k true v) ≠ 0 := by
        rw [weight_insertNth_true_eq_succ_pp]; omega
      simp only [hw3, ↓reduceDIte, hne3, ↓reduceIte, Polynomial.eval_one, one_mul, eval_X,
        GlobalO1LevelIdeal.w3PerturbInit, hpos]
      split_ifs <;> simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm]
    · have hv3 : Cube.weight v = 3 := (hslot_w3 k v).mp hw4
      simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, hv3, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_neg, map_neg, hlb_ev]
      ring
    · have hw5' : Cube.weight (Fin.insertNth k true v) = 5 := by
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pp k
      have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp only [hw5', hne3, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have huD_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperD4 Q (C c) k v) =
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
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pp k
      have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp only [hw5', hne3, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have hub_ev (k : Fin 5) (ε : K) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperB4 Q k) =
        (∏ v : Vertex 4, (slotS v).eval ε) * (ubQ k).eval ε := by
    rw [upperB4, eval_homog4, eval_homog4U_pp, ← homog4_smul_slots_pp Q (fun v ↦ (slotS v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
    · funext v; simpa using huD_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
  have hua_ev (k : Fin 5) (ε : K) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperA4 Q k) =
        (∏ v : Vertex 4, (slotS v).eval ε) * (uaQ k).eval ε := by
    rw [upperA4, eval_homog4, eval_homog4U_pp, ← homog4_smul_slots_pp Q (fun v ↦ (slotS v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
    · funext v; simpa using huD_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
  -- For every `ε ≠ 0`, `crossQ.eval ε = 0`, so `crossQ = 0` (since `K` is infinite), hence `crossQ.eval 0 = 0`!
  have hcrossQ_nz (ε : K) (hε : ε ≠ 0) : crossQ.eval ε = 0 := by
    have hc0 : eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (crossPoly4 Q i 0) = 0 := by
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
    rw [eval_homog4U_pp, eval_topB]
    have hsc := homog4_scaled hQ
      (n := fun v ↦ (uNQ 0 k v).eval 0) (d := fun v ↦ (uDQ 1 k v).eval 0)
      (f := topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 0) (by
        intro v
        simp only [uNQ, uDQ]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · have hv_w : Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 :=
            weight_insertNth_true_eq_succ_pp k v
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
            exact missCoord_insertNth_true_lagW3_pp k (lagW3Idx v)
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
          simp [weight_insertNth_true_top4V_pp k, topProfile_top4V])
    exact hsc
  have huaQ0 (k : Fin 5) :
      (uaQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) *
        eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) := by
    -- Notice `eval 0 (uaQ k) = eval 0 (homog4U_pp Q (uNQ 1 k) (uDQ 0 k))`
    -- By linearity of `homog4` in the `top4V` slot:
    -- `homog4 Q n_1 d_0 = homog4 Q (update n_0 top4V 1) (update d_1 top4V 0)`
    -- `= homog4 Q (update n_0 top4V 1) (update d_1 top4V 1) - homog4 Q (update n_0 top4V 0) (update d_1 top4V 1)`!
    have hsplit : (uaQ k).eval 0 =
        homog4 Q (update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
          (fun v ↦ (uDQ 1 k v).eval 0) -
        (ubQ k).eval 0 := by
      rw [eval_homog4U_pp, eval_homog4U_pp]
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
          simp [uNQ, weight_insertNth_true_top4V_pp k]
        have hT_n0 : (uNQ 0 k top4V).eval 0 = 0 := by
          simp [uNQ, weight_insertNth_true_top4V_pp k]
        have hT_d1 : (uDQ 1 k top4V).eval 0 = 1 := by
          simp [uDQ, weight_insertNth_true_top4V_pp k]
        have hT_d0 : (uDQ 0 k top4V).eval 0 = 0 := by
          simp [uDQ, weight_insertNth_true_top4V_pp k]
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
          simp [uDQ, weight_insertNth_true_top4V_pp k, topProfile_top4V]
        · rw [update_of_ne hvt]
          simp only [uNQ, uDQ]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · have hv_w : Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 :=
              weight_insertNth_true_eq_succ_pp k v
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
              exact missCoord_insertNth_true_lagW3_pp k (lagW3Idx v)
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


/-! ## Four-step shift proportionality from algebraic independence -/

end BotPathLimit

section GeneralPathLimit

variable {K : Type*} [Field K]

/-- The limit upper profile of face `k`: the initial values `a₀` at the vertices of weight less
than four, the values `z` at the vertices of weight four, and `c` at the top. -/
def limitUpper4 (a₀ : InitialData 4 K) (z : Fin 5 → K) (k : Fin 5) (c : K) (v : Vertex 4) : K :=
  if h : Cube.weight (Fin.insertNth k true v) < 4 then a₀ ⟨_, h⟩
  else if Cube.weight (Fin.insertNth k true v) = 4 then z (missCoord (Fin.insertNth k true v))
  else c

/-- **Limit of the cross identity along a polynomial path of initial data.** Let `Q` be
multiaffine with vanishing cross polynomials and let `aP` be a path of initial data (each of the
26 initial values is a polynomial in `ε`). Suppose that on every lower face `j` the slope and the
constant term along the path are `ε ^ r j` times polynomials `qA j`, `qB j` in `ε`, with
`(qA j).eval 0 ≠ 0`. Then the upper faces built from the initial data at `ε = 0` and the limit
values `z j = -(qB j).eval 0 / (qA j).eval 0` satisfy the cross identity: the constant term of
face `i` times the slope of face `0` equals the constant term of face `0` times the slope of
face `i`. The lower faces may be indeterminate at `ε = 0` (`r j > 0`). -/
theorem crossPoly4_path_limit [Infinite K] {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (hcross : ∀ i : Fin 5, crossPoly4 Q i 0 = 0)
    (aP : InitialVertex 4 → Polynomial K) (r : Fin 5 → ℕ) (qA qB : Fin 5 → Polynomial K)
    (hA_ev : ∀ (j : Fin 5) (ε : K),
      eval (fun w ↦ (aP w).eval ε) (lowerA4 Q j) = ε ^ r j * (qA j).eval ε)
    (hB_ev : ∀ (j : Fin 5) (ε : K),
      eval (fun w ↦ (aP w).eval ε) (lowerB4 Q j) = ε ^ r j * (qB j).eval ε)
    (hα : ∀ j, (qA j).eval 0 ≠ 0) (i : Fin 5) :
    Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i 0) *
        (Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) 0 1) -
          Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) 0 0)) =
      Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) 0 0) *
        (Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i 1) -
          Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i 0)) := by
  classical
  set z : Fin 5 → K := fun j ↦ -(qB j).eval 0 / (qA j).eval 0 with hz
  set a₀ : InitialData 4 K := fun w ↦ (aP w).eval 0 with ha₀
  let slotS (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if Cube.weight (Fin.insertNth k true v) = 4 then
      Polynomial.X ^ r (missCoord (Fin.insertNth k true v))
    else 1
  let uNQ (c : Polynomial K) (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if hw : Cube.weight (Fin.insertNth k true v) < 4 then aP ⟨Fin.insertNth k true v, hw⟩
    else if Cube.weight (Fin.insertNth k true v) = 4 then
      -qB (missCoord (Fin.insertNth k true v))
    else c
  let uDQ (c : Polynomial K) (k : Fin 5) (v : Vertex 4) : Polynomial K :=
    if Cube.weight (Fin.insertNth k true v) < 4 then 1
    else if Cube.weight (Fin.insertNth k true v) = 4 then
      qA (missCoord (Fin.insertNth k true v))
    else c
  let ubQ (k : Fin 5) : Polynomial K := homog4U_pp Q (uNQ 0 k) (uDQ 1 k)
  let uaQ (k : Fin 5) : Polynomial K := homog4U_pp Q (uNQ 1 k) (uDQ 0 k)
  let crossQ : Polynomial K := ubQ i * uaQ 0 - ubQ 0 * uaQ i
  have huN_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K)
      (v : Vertex 4) :
      eval (fun w ↦ (aP w).eval ε) (upperN4 Q (C c) k v) =
        (slotS k v).eval ε * (uNQ cP k v).eval ε := by
    simp only [upperN4, slotS, uNQ]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · have hne4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := by omega
      simp only [hw3, ↓reduceDIte, hne4, ↓reduceIte, Polynomial.eval_one, one_mul, eval_X]
    · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_neg, map_neg, hB_ev]
      ring
    · have hw5' : Cube.weight (Fin.insertNth k true v) = 5 := by
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pp k
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have huD_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K)
      (v : Vertex 4) :
      eval (fun w ↦ (aP w).eval ε) (upperD4 Q (C c) k v) =
        (slotS k v).eval ε * (uDQ cP k v).eval ε := by
    simp only [upperD4, slotS, uDQ]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · have hne4 : Cube.weight (Fin.insertNth k true v) ≠ 4 := by omega
      simp [hw3, hne4]
    · simp only [hw4, lt_irrefl, ↓reduceIte, Polynomial.eval_pow, Polynomial.eval_X, hA_ev]
    · have hw5' : Cube.weight (Fin.insertNth k true v) = 5 := by
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pp k
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have hub_ev (k : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (upperB4 Q k) =
        (∏ v : Vertex 4, (slotS k v).eval ε) * (ubQ k).eval ε := by
    rw [upperB4, eval_homog4, eval_homog4U_pp,
      ← homog4_smul_slots_pp Q (fun v ↦ (slotS k v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
    · funext v; simpa using huD_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
  have hua_ev (k : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (upperA4 Q k) =
        (∏ v : Vertex 4, (slotS k v).eval ε) * (uaQ k).eval ε := by
    rw [upperA4, eval_homog4, eval_homog4U_pp,
      ← homog4_smul_slots_pp Q (fun v ↦ (slotS k v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
    · funext v; simpa using huD_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
  have hcrossQ_nz (ε : K) (hε : ε ≠ 0) : crossQ.eval ε = 0 := by
    have hc0 : eval (fun w ↦ (aP w).eval ε) (crossPoly4 Q i 0) = 0 := by
      rw [hcross i, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_ev, hua_ev] at hc0
    have hSne (k : Fin 5) : (∏ v : Vertex 4, (slotS k v).eval ε) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
        dsimp only [slotS]; split_ifs
        · simp [pow_ne_zero _ hε]
        · simp
    have hfac : (∏ v : Vertex 4, (slotS i v).eval ε) * (∏ v : Vertex 4, (slotS 0 v).eval ε) *
        crossQ.eval ε = 0 := by
      simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination hc0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hSne i) (hSne 0))
  have hcrossQ0 : crossQ = 0 := by
    by_contra hne
    have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton (0 : K)).infinite_compl
    have hsub : ({0}ᶜ : Set K) ⊆ (crossQ.roots.toFinset : Set K) := fun ε hε ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      exact hcrossQ_nz ε hε
    exact hinf ((crossQ.roots.toFinset.finite_toSet).subset hsub)
  have hscale_ne (k : Fin 5) : (∏ v : Vertex 4, (uDQ 1 k v).eval 0) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
    simp only [uDQ]
    split_ifs with h1 h2
    · simp
    · exact hα _
    · simp
  have hprof (k : Fin 5) (c : K) (n : Vertex 4 → K)
      (hn : ∀ v, v ≠ top4V → n v = (uNQ 0 k v).eval 0) (hnT : n top4V = c) (v : Vertex 4) :
      n v = (uDQ 1 k v).eval 0 * limitUpper4 a₀ z k c v := by
    by_cases hvt : v = top4V
    · subst hvt
      simp [uDQ, limitUpper4, weight_insertNth_true_top4V_pp k, hnT]
    · rw [hn v hvt]
      simp only [uNQ, uDQ, limitUpper4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, ha₀]
      · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_neg, hz]
        exact (mul_div_cancel₀ _ (hα _)).symm
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hvt
  have hubQ0 (k : Fin 5) :
      (ubQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) * Q (limitUpper4 a₀ z k 0) := by
    rw [eval_homog4U_pp]
    exact homog4_scaled hQ (hprof k 0 (fun v ↦ (uNQ 0 k v).eval 0) (fun _ _ ↦ rfl)
      (by simp [uNQ, weight_insertNth_true_top4V_pp k]))
  have huaQ0 (k : Fin 5) :
      (uaQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) *
        (Q (limitUpper4 a₀ z k 1) - Q (limitUpper4 a₀ z k 0)) := by
    have hsplit : (uaQ k).eval 0 =
        homog4 Q (update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
          (fun v ↦ (uDQ 1 k v).eval 0) -
        (ubQ k).eval 0 := by
      rw [eval_homog4U_pp, eval_homog4U_pp]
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
          simp [uNQ, weight_insertNth_true_top4V_pp k]
        have hT_n0 : (uNQ 0 k top4V).eval 0 = 0 := by
          simp [uNQ, weight_insertNth_true_top4V_pp k]
        have hT_d1 : (uDQ 1 k top4V).eval 0 = 1 := by
          simp [uDQ, weight_insertNth_true_top4V_pp k]
        have hT_d0 : (uDQ 0 k top4V).eval 0 = 0 := by
          simp [uDQ, weight_insertNth_true_top4V_pp k]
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
    have hsc1 := homog4_scaled hQ (hprof k 1 (update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
      (fun v hv ↦ update_of_ne hv _ _) (update_self _ _ _))
    rw [hsc1]
    ring
  have h0 := congrArg (Polynomial.eval 0) hcrossQ0
  simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hubQ0,
    huaQ0] at h0
  have hfac : (∏ v : Vertex 4, (uDQ 1 i v).eval 0) * (∏ v : Vertex 4, (uDQ 1 0 v).eval 0) *
      (Q (limitUpper4 a₀ z i 0) * (Q (limitUpper4 a₀ z 0 1) - Q (limitUpper4 a₀ z 0 0)) -
        Q (limitUpper4 a₀ z 0 0) * (Q (limitUpper4 a₀ z i 1) - Q (limitUpper4 a₀ z i 0))) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne i) (hscale_ne 0)))

end GeneralPathLimit

section FaceDetBlowup

variable {K : Type*} [Field K]

private theorem eval_aeval_poly_pp {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

/-- The restriction of a polynomial to an affine line is a univariate polynomial. -/
private theorem exists_linePoly_pp (F : MvPolynomial (Fin 4) K) (t : K) (u : Fin 4 → K) :
    ∃ q : Polynomial K, ∀ ε : K, eval (fun m ↦ t + ε * u m) F = q.eval ε := by
  refine ⟨aeval (fun m ↦ Polynomial.C t + Polynomial.C (u m) * Polynomial.X) F, fun ε ↦ ?_⟩
  rw [eval_aeval_poly_pp]
  refine congrArg (fun f ↦ eval f F) (funext fun m ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

private theorem topProfile_eq_update_bot_pp (c x₁ x₂ : K) (y : Fin 4 → K) (z : K) :
    topProfile c x₁ x₂ y z = update (topProfile 0 x₁ x₂ y z) bot4V c := by
  funext v
  by_cases hv : v = bot4V
  · subst hv
    simp [topProfile, show Cube.weight bot4V = 0 by decide]
  · rw [update_of_ne hv]
    have hw : Cube.weight v ≠ 0 := by
      revert v; decide
    simp [topProfile, hw]

/-- `eval y (topA P c x₁ x₂)` is affine in the bottom value `c`. -/
theorem eval_topA_bot_affine {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₁ x₂ : K) (y : Fin 4 → K) :
    ∃ D E : K, ∀ c : K, eval y (topA P c x₁ x₂) = c * D + E := by
  classical
  have hdeg : (pderiv top4V P).degreeOf bot4V ≤ 1 :=
    (degreeOf_pderiv_le' top4V bot4V P).trans (hMA bot4V)
  refine ⟨eval (topProfile 0 x₁ x₂ y 0) (pderiv bot4V (pderiv top4V P)),
    eval (update (topProfile 0 x₁ x₂ y 0) bot4V 0) (pderiv top4V P), fun c ↦ ?_⟩
  rw [eval_topA, topProfile_eq_update_bot_pp c]
  exact eval_update_of_degreeOf_le_one hdeg _ c

/-- `eval y (topB P c x₁ x₂)` is affine in the bottom value `c`. -/
theorem eval_topB_bot_affine {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₁ x₂ : K) (y : Fin 4 → K) :
    ∃ D E : K, ∀ c : K, eval y (topB P c x₁ x₂) = c * D + E := by
  classical
  refine ⟨eval (topProfile 0 x₁ x₂ y 0) (pderiv bot4V P),
    eval (update (topProfile 0 x₁ x₂ y 0) bot4V 0) P, fun c ↦ ?_⟩
  rw [eval_topB, topProfile_eq_update_bot_pp c]
  exact eval_update_of_degreeOf_le_one (hMA bot4V) _ c

/-- The vector `E = α₃ b − β₃ a` at `(x₀, x₁, x₂; x₃)`: `a`, `b` are the order-1 diagonal
derivative vectors of `topA P x₀ x₁ x₂`, `topB P x₀ x₁ x₂` at `x₃`, and `α₃`, `β₃` are the
diagonal values of `topA P (x₀ + 1) x₁ x₂`, `topB P (x₀ + 1) x₁ x₂` at `x₃`. At a pole triple,
`α₃ = α(x₁, x₂, x₃)`, `β₃ = β(x₁, x₂, x₃)`, and `E / α₃` is the weight-3 part of the gradient of `P`
at the layered point `(x₀, x₁, x₂, x₃, −β₃/α₃)`. -/
def poleGradE (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (m : Fin 4) : K :=
  eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) * diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m -
    eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) * diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m

private theorem faceVec_lin_pp (α₃ β₃ : K) (a b : Fin 4 → K) (j : Fin 5) (e : Edge5) :
    faceVec (fun m ↦ α₃ * b m - β₃ * a m) j e = α₃ * faceVec b j e - β₃ * faceVec a j e := by
  unfold faceVec
  split_ifs <;> ring

/-- **Blow-up at a pole triple along the path `x₀ + ε`.** Let `P` be multiaffine with vanishing
cross polynomials and `(x₀, x₁, x₂)` a pole triple. If some `5 × 5` minor of the face matrix of
`E = poleGradE P x₀ x₁ x₂ x₃` is nonzero, then `topB P x₁ x₂ x₃` and `topA P x₁ x₂ x₃` are
proportional on all of `K⁴`. -/
theorem topPropAt_of_poleTriple_of_faceDet_ne_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i : Fin 5, crossPoly4 (polyFn P) i 0 = 0)
    {x₀ x₁ x₂ x₃ : K} (hpole : PoleTriple P x₀ x₁ x₂) (ι : Fin 5 → Edge5)
    (hdet : (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradE P x₀ x₁ x₂ x₃) j (ι k)).det ≠ 0) :
    TopPropAt P x₁ x₂ x₃ := by
  classical
  set a : Fin 4 → K := diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) with ha_def
  set b : Fin 4 → K := diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) with hb_def
  set α₃ : K := eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) with hα₃
  set β₃ : K := eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) with hβ₃
  have hE : poleGradE P x₀ x₁ x₂ x₃ = fun m ↦ α₃ * b m - β₃ * a m := rfl
  have hAMA := isMultiAffine_topA hMA x₀ x₁ x₂
  have hBMA := isMultiAffine_topB hMA x₀ x₁ x₂
  let pa : Fin 5 → MvPolynomial Edge5 K :=
    fun j ↦ (∑ e : Edge5, C (faceVec a j e) * X e) + C α₃
  let pb : Fin 5 → MvPolynomial Edge5 K :=
    fun j ↦ (∑ e : Edge5, C (faceVec b j e) * X e) + C β₃
  have hpa_eval (j : Fin 5) (u : Edge5 → K) :
      eval u (pa j) = (∑ m : Fin 4, a m * u (edge5Of j m)) + α₃ := by
    simp only [pa, map_add, map_sum, map_mul, eval_C, eval_X, sum_faceVec_mul]
  have hpb_eval (j : Fin 5) (u : Edge5 → K) :
      eval u (pb j) = (∑ m : Fin 4, b m * u (edge5Of j m)) + β₃ := by
    simp only [pb, map_add, map_sum, map_mul, eval_C, eval_X, sum_faceVec_mul]
  have hpd (c : Fin 4 → K) (c₀ : K) (j : Fin 5) (e' : Edge5) :
      eval (0 : Edge5 → K) (pderiv e' ((∑ e : Edge5, C (faceVec c j e) * X e) + C c₀)) =
        faceVec c j e' := by
    simp only [map_add, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
      add_zero, map_mul, eval_C, mul_zero, Pi.single_apply]
    simp
  -- the Jacobian at `u = 0` is the face matrix of `E`
  have hdet_v : (Matrix.of fun i j : Fin 5 ↦
      eval (0 : Edge5 → K) (pa i * pderiv (ι j) (pb i) - pb i * pderiv (ι j) (pa i))).det ≠ 0 := by
    have hmat : (Matrix.of fun i j : Fin 5 ↦
        eval (0 : Edge5 → K) (pa i * pderiv (ι j) (pb i) - pb i * pderiv (ι j) (pa i))) =
        Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradE P x₀ x₁ x₂ x₃) j (ι k) := by
      ext i j
      simp only [Matrix.of_apply, map_sub, map_mul, hpa_eval, hpb_eval, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, hE, faceVec_lin_pp]
      rw [show pderiv (ι j) (pb i) = pderiv (ι j) ((∑ e : Edge5, C (faceVec b i e) * X e) + C β₃)
        from rfl, show pderiv (ι j) (pa i) =
          pderiv (ι j) ((∑ e : Edge5, C (faceVec a i e) * X e) + C α₃) from rfl, hpd, hpd]
    rw [hmat]
    exact hdet
  have hpa_ne : ∀ j : Fin 5, pa j ≠ 0 := by
    intro j h0
    have hα0 : α₃ = 0 := by
      have := congrArg (MvPolynomial.eval (0 : Edge5 → K)) h0
      rw [hpa_eval, map_zero] at this
      simpa using this
    have ha0 : ∀ m : Fin 4, a m = 0 := by
      intro m
      have := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = edge5Of j m then (1 : K) else 0)) h0
      rw [hpa_eval, map_zero, hα0, add_zero, Finset.sum_eq_single m] at this
      · simpa using this
      · intro m' _ hm'
        have hne : edge5Of j m' ≠ edge5Of j m := fun h ↦ hm' (edge5Of_injective_right j h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ m) h
    apply hdet
    have hz : (Matrix.of fun j k : Fin 5 ↦ faceVec (poleGradE P x₀ x₁ x₂ x₃) j (ι k)) = 0 := by
      ext i k
      have hfa : faceVec a i (ι k) = 0 := by
        unfold faceVec; split_ifs <;> simp [ha0]
      rw [Matrix.of_apply, Matrix.zero_apply, hE, faceVec_lin_pp, hfa, hα0]
      ring
    rw [hz]
    exact Matrix.det_zero
  have hind := algIndep_neg_div_poly_of_jacobian pa pb hpa_ne (0 : Edge5 → K) ι hdet_v
  unfold TopPropAt
  refine proportional_of_algIndep_cross hpa_ne hind fun u hu ↦ ?_
  -- expansions along the path `x₀ + ε`
  have hexp (topF : K → MvPolynomial (Fin 4) K)
      (haff : ∀ y : Fin 4 → K, ∃ D E : K, ∀ c : K, eval y (topF c) = c * D + E)
      (hFMA : ∀ m : Fin 4, (topF x₀).degreeOf m ≤ 1)
      (hdiag : ∀ t : K, eval (fun _ ↦ t) (topF x₀) = 0) (j : Fin 5) :
      ∃ q : Polynomial K,
        q.eval 0 = (∑ m : Fin 4, diagTaylor1Vec x₃ (topF x₀) m * u (edge5Of j m)) +
          eval (fun _ ↦ x₃) (topF (x₀ + 1)) ∧
        ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topF (x₀ + ε)) = ε ^ 1 * q.eval ε := by
    obtain ⟨c2, c3, c4, hord⟩ := eval_diag_shift_order1 hFMA hdiag x₃
      (fun m ↦ u (edge5Of j m))
    obtain ⟨q1, hq1⟩ := exists_linePoly_pp (topF (x₀ + 1)) x₃ (fun m ↦ u (edge5Of j m))
    obtain ⟨q0, hq0⟩ := exists_linePoly_pp (topF x₀) x₃ (fun m ↦ u (edge5Of j m))
    refine ⟨Polynomial.C (∑ m : Fin 4, diagTaylor1Vec x₃ (topF x₀) m * u (edge5Of j m)) +
      Polynomial.C c2 * Polynomial.X + Polynomial.C c3 * Polynomial.X ^ 2 +
      Polynomial.C c4 * Polynomial.X ^ 3 + (q1 - q0), ?_, fun ε ↦ ?_⟩
    · have h1 := hq1 0
      have h0 := hq0 0
      simp only [zero_mul, add_zero] at h1 h0
      rw [hdiag x₃] at h0
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, ← h1, ← h0]
      ring
    · obtain ⟨D, E, hDE⟩ := haff (fun m ↦ x₃ + ε * u (edge5Of j m))
      have e0 := hDE x₀
      have e1 := hDE (x₀ + 1)
      have eε := hDE (x₀ + ε)
      rw [hq0 ε] at e0
      rw [hq1 ε] at e1
      have hordε := hord ε
      rw [hq0 ε] at hordε
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_sub, pow_one]
      rw [eε]
      linear_combination hordε + (ε - 1) * e0 - ε * e1
  have hA_exp (j : Fin 5) : ∃ qA : Polynomial K, qA.eval 0 = eval u (pa j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P (x₀ + ε) x₁ x₂) =
        ε ^ 1 * qA.eval ε := by
    obtain ⟨q, hq0, hq⟩ := hexp (fun c ↦ topA P c x₁ x₂) (eval_topA_bot_affine hMA x₁ x₂)
      hAMA hpole.1 j
    exact ⟨q, by rw [hq0, hpa_eval], hq⟩
  have hB_exp (j : Fin 5) : ∃ qB : Polynomial K, qB.eval 0 = eval u (pb j) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P (x₀ + ε) x₁ x₂) =
        ε ^ 1 * qB.eval ε := by
    obtain ⟨q, hq0, hq⟩ := hexp (fun c ↦ topB P c x₁ x₂) (eval_topB_bot_affine hMA x₁ x₂)
      hBMA hpole.2 j
    exact ⟨q, by rw [hq0, hpb_eval], hq⟩
  exact crossPoly4_w3_limit_botPath hMA hcross (fun ε ↦ x₀ + ε) x₁ x₂ x₃ u 1
    (fun j ↦ eval u (pa j)) (fun j ↦ eval u (pb j)) hu hA_exp hB_exp 4

end FaceDetBlowup

end IntegrableSystems.BHCC.GlobalO1Branch2W2
