module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2PoleGrad

/-!
# World II: the weight-3 gradient vanishes at generic pole triples (lane L7h)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`. It proves the residual
`HypWorldIIS2PoleGradLine` of lane L7g's fourth split, so that `HypWorldIIS2` follows from
`HypWorldIIS2PoleGradZero` alone, and in that residual the hypothesis on `poleGradE` is a theorem.

Let `P` be multiaffine with all cross polynomials `crossPoly4 (polyFn P) i j` zero, `allDegDisc P = 0`
and `wronskian0 (complementPoly P) = 0` (World II; `P` need not be in S2).

* `poleGradE_eq_zero_of_genericPoleTriple`: at every generic pole triple `(x₀, x₁, x₂)` and every
  `x₃`, `poleGradE P x₀ x₁ x₂ x₃ = 0`. So the four face-line strata of
  `poleGradE_strata_of_genericPoleTriple` are empty.

Proof. Let `E = poleGradE P x₀ x₁ x₂ x₃ ≠ 0` lie on a face line and let `E m ≠ 0`. The order-1
vectors of `topA`, `topB` are `a = a' ℓ`, `b = b' ℓ` with `ℓ` on the same line, and along the path
"bottom `x₀ + ε`, weight 3 `x₃ + ε u`" the limit of the lower solve on face `j` is
`μ(t_j)`, `μ(t) = −(β₃ + b' t)/(α₃ + a' t)`, `t_j = ℓ · u⁽ʲ⁾`. The upper faces `m` and `m + 1` of
the five-cube see the same limit values except in slot `m` (`crossPoly4_w3_limit_botPath_pair`
gives the cross identity of this pair). The three common values are free and the two values in
slot `m` differ, so the slot-`m` Wronskian of `(topA, topB) P x₁ x₂ x₃` vanishes
(`topSlotPropAt_of_poleTriple_of_line`): the top solve on the profile `(x₁, x₂, x₃)` does not
depend on its `m`-th weight-3 value (`TopSlotPropAt`). This holds on a dense set of triples, hence
at every triple (`topSlotPropAt_all_of_genericPole`), in particular at `(c, x₁, x₂)` for all `c`.
Comparing with the diagonal values `(c − x₀) α₃`, `(c − x₀) β₃` gives `E m = 0`
(`poleGradE_eq_zero_of_topSlotPropAt`).

The pairs used: slot `0` for the lines `(1,−1,0,0)` and `(1,−1,1,−1)`, slot `3` for `(0,0,1,−1)`,
slot `1` for `(0,1,−1,0)`.

**Fifth split (weight-2 perturbations).** `crossPoly4_path_limit_pair` is `crossPoly4_path_limit`
for an arbitrary pair of upper faces; `layeredZero_firstOrder_pair_cross` is the first-order
blow-up at a layered zero of the top pair `(∂_top P, P|_{top = 0})` along an arbitrary direction
of the 26 initial data; `exists_bot_w3_faceForms_eq` says that the five forms `α₃ s₀ + a · u⁽ʲ⁾`
are independent for a zero-sum `a ≠ 0`. With `poleGradE = 0` they give

* `topSlotPropAt_of_layeredZero_of_weight2`: at a layered pole point with `α₃ ≠ 0`, `a ≠ 0` and a
  nonzero weight-2 entry of `α₃ ∇B − β₃ ∇A`, the top solve on the profile `(x₁, x₂, x₃)` does not
  depend on any weight-3 slot;
* `topSlotPropAt_all_or_weight2_degenerate`: either `TopSlotPropAt P p q r m` holds for all
  triples and slots, or `α₃ · a_n · (α₃ DB v₂ − β₃ DA v₂) = 0` at every generic pole triple, every
  `x₃`, every `n` and every weight-2 vertex `v₂`.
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

section PairLimit

private theorem weight_insertNth_true_eq_succ_pl (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
  revert k v; decide

private theorem weight_insertNth_true_eq_four_iff_pl (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v) = 4 ↔ Cube.weight v = 3 := by
  revert k v; decide

private theorem missCoord_insertNth_true_lagW3_pl (k : Fin 5) (m : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 m)) = k.succAbove m := by
  revert k m; decide

private theorem weight_insertNth_true_top4V_pl (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V) = 5 := by
  revert k; decide


variable {K : Type*} [Field K]

/-- Univariate polynomial version of `homog4` over `Polynomial K`. -/
private noncomputable def homog4U_pl (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) : Polynomial K :=
  ∑ S : Finset (Vertex 4), Polynomial.C (Q (boolVec4 S)) *
    ((∏ v ∈ S, n v) * ∏ v ∈ Sᶜ, (d v - n v))

private theorem eval_homog4U_pl (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → Polynomial K) (ε : K) :
    (homog4U_pl Q n d).eval ε = homog4 Q (fun v ↦ (n v).eval ε) (fun v ↦ (d v).eval ε) := by
  simp only [homog4U_pl, homog4, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_prod, Polynomial.eval_sub, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.eval_C]

private theorem homog4_smul_slots_pl (Q : (Vertex 4 → K) → K)
    (s n d : Vertex 4 → K) :
    homog4 Q (fun v ↦ s v * n v) (fun v ↦ s v * d v) =
      (∏ v : Vertex 4, s v) * homog4 Q n d := by
  simp only [homog4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsub : ∀ v : Vertex 4, s v * d v - s v * n v = s v * (d v - n v) :=
    fun v ↦ (mul_sub (s v) (d v) (n v)).symm
  simp only [hsub, Finset.prod_mul_distrib]
  rw [mul_mul_mul_comm (∏ v ∈ S, s v), Finset.prod_mul_prod_compl S s, mul_left_comm]

/-- **`ε → 0` limit of one cross polynomial along a moving bottom value.** This is
`crossPoly4_w3_limit_botPath` for an arbitrary pair `(i, i₀)` of upper faces; the proof is the same.
For the initial data "bottom `x0f ε`, weight 1 `x₁`, weight 2 `x₂`, weight 3 `x₃ + ε u`", suppose
that on every lower face `j` the slope `topA P (x0f ε) x₁ x₂` and the constant term
`topB P (x0f ε) x₁ x₂` are `ε ^ r` times polynomials in `ε` with values `α j ≠ 0` and `β j` at
`ε = 0`. Then `z j = -β j / α j` satisfies the cross equation of the upper faces `i`, `i₀` for
`topA`, `topB` at `(x₁, x₂, x₃)`. -/
theorem crossPoly4_w3_limit_botPath_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (i i₀ : Fin 5) (hcross : crossPoly4 (polyFn P) i i₀ = 0)
    (x0f : K → K) (x₁ x₂ x₃ : K) (u : Edge5 → K) (r : ℕ) (α β : Fin 5 → K) (hα : ∀ j, α j ≠ 0)
    (hA_exp : ∀ j : Fin 5, ∃ qA : Polynomial K, qA.eval 0 = α j ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P (x0f ε) x₁ x₂) =
        ε ^ r * qA.eval ε)
    (hB_exp : ∀ j : Fin 5, ∃ qB : Polynomial K, qB.eval 0 = β j ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P (x0f ε) x₁ x₂) =
        ε ^ r * qB.eval ε) :
    let z : Fin 5 → K := fun j ↦ -β j / α j
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i₀.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (i₀.succAbove m)) (topB P x₁ x₂ x₃) *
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
  let ubQ (k : Fin 5) : Polynomial K := homog4U_pl Q (uNQ 0 k) (uDQ 1 k)
  let uaQ (k : Fin 5) : Polynomial K := homog4U_pl Q (uNQ 1 k) (uDQ 0 k)
  let crossQ : Polynomial K := ubQ i * uaQ i₀ - ubQ i₀ * uaQ i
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
  have hslot_w3 := weight_insertNth_true_eq_four_iff_pl
  have huN_ev (c : K) (cP : Polynomial K) (hcP : cP.eval = fun _ ↦ c) (k : Fin 5) (ε : K) (v : Vertex 4) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperN4 Q (C c) k v) =
        (slotS v).eval ε * (uNQ cP k v).eval ε := by
    simp only [upperN4, slotS, uNQ]
    rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
    · have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      have hpos : Cube.weight (Fin.insertNth k true v) ≠ 0 := by
        rw [weight_insertNth_true_eq_succ_pl]; omega
      simp only [hw3, ↓reduceDIte, hne3, ↓reduceIte, Polynomial.eval_one, one_mul, eval_X,
        GlobalO1LevelIdeal.w3PerturbInit, hpos]
      split_ifs <;> simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_X, mul_comm]
    · have hv3 : Cube.weight v = 3 := (hslot_w3 k v).mp hw4
      simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, hv3, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_neg, map_neg, hlb_ev]
      ring
    · have hw5' : Cube.weight (Fin.insertNth k true v) = 5 := by
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pl k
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
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pl k
      have hne3 : Cube.weight v ≠ 3 := fun hv3 ↦ by
        have := (hslot_w3 k v).mpr hv3; omega
      simp only [hw5', hne3, show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have hub_ev (k : Fin 5) (ε : K) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperB4 Q k) =
        (∏ v : Vertex 4, (slotS v).eval ε) * (ubQ k).eval ε := by
    rw [upperB4, eval_homog4, eval_homog4U_pl, ← homog4_smul_slots_pl Q (fun v ↦ (slotS v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
    · funext v; simpa using huD_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
  have hua_ev (k : Fin 5) (ε : K) :
      eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (upperA4 Q k) =
        (∏ v : Vertex 4, (slotS v).eval ε) * (uaQ k).eval ε := by
    rw [upperA4, eval_homog4, eval_homog4U_pl, ← homog4_smul_slots_pl Q (fun v ↦ (slotS v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
    · funext v; simpa using huD_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
  -- For every `ε ≠ 0`, `crossQ.eval ε = 0`, so `crossQ = 0` (since `K` is infinite), hence `crossQ.eval 0 = 0`!
  have hcrossQ_nz (ε : K) (hε : ε ≠ 0) : crossQ.eval ε = 0 := by
    have hc0 : eval (w3PerturbInit (x0f ε) x₁ x₂ x₃ u ε) (crossPoly4 Q i i₀) = 0 := by
      rw [hcross, map_zero]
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
    rw [eval_homog4U_pl, eval_topB]
    have hsc := homog4_scaled hQ
      (n := fun v ↦ (uNQ 0 k v).eval 0) (d := fun v ↦ (uDQ 1 k v).eval 0)
      (f := topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) 0) (by
        intro v
        simp only [uNQ, uDQ]
        rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
        · have hv_w : Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 :=
            weight_insertNth_true_eq_succ_pl k v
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
            exact missCoord_insertNth_true_lagW3_pl k (lagW3Idx v)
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
          simp [weight_insertNth_true_top4V_pl k, topProfile_top4V])
    exact hsc
  have huaQ0 (k : Fin 5) :
      (uaQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) *
        eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) := by
    -- Notice `eval 0 (uaQ k) = eval 0 (homog4U_pl Q (uNQ 1 k) (uDQ 0 k))`
    -- By linearity of `homog4` in the `top4V` slot:
    -- `homog4 Q n_1 d_0 = homog4 Q (update n_0 top4V 1) (update d_1 top4V 0)`
    -- `= homog4 Q (update n_0 top4V 1) (update d_1 top4V 1) - homog4 Q (update n_0 top4V 0) (update d_1 top4V 1)`!
    have hsplit : (uaQ k).eval 0 =
        homog4 Q (update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
          (fun v ↦ (uDQ 1 k v).eval 0) -
        (ubQ k).eval 0 := by
      rw [eval_homog4U_pl, eval_homog4U_pl]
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
          simp [uNQ, weight_insertNth_true_top4V_pl k]
        have hT_n0 : (uNQ 0 k top4V).eval 0 = 0 := by
          simp [uNQ, weight_insertNth_true_top4V_pl k]
        have hT_d1 : (uDQ 1 k top4V).eval 0 = 1 := by
          simp [uDQ, weight_insertNth_true_top4V_pl k]
        have hT_d0 : (uDQ 0 k top4V).eval 0 = 0 := by
          simp [uDQ, weight_insertNth_true_top4V_pl k]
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
          simp [uDQ, weight_insertNth_true_top4V_pl k, topProfile_top4V]
        · rw [update_of_ne hvt]
          simp only [uNQ, uDQ]
          rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
          · have hv_w : Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 :=
              weight_insertNth_true_eq_succ_pl k v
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
              exact missCoord_insertNth_true_lagW3_pl k (lagW3Idx v)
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
  have hfac : (∏ v : Vertex 4, (uDQ 1 i v).eval 0) * (∏ v : Vertex 4, (uDQ 1 i₀ v).eval 0) *
      (eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
        eval (fun m ↦ z (i₀.succAbove m)) (topA P x₁ x₂ x₃) -
       eval (fun m ↦ z (i₀.succAbove m)) (topB P x₁ x₂ x₃) *
        eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃)) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne i) (hscale_ne i₀)))

end PairLimit

section GeneralPathLimitPair

variable {K : Type*} [Field K]

/-- **Limit of one cross identity along a polynomial path of initial data.** This is
`crossPoly4_path_limit` for an arbitrary pair `(i, i₀)` of upper faces; the proof is the same. -/
theorem crossPoly4_path_limit_pair [Infinite K] {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (i i₀ : Fin 5) (hcross : crossPoly4 Q i i₀ = 0)
    (aP : InitialVertex 4 → Polynomial K) (r : Fin 5 → ℕ) (qA qB : Fin 5 → Polynomial K)
    (hA_ev : ∀ (j : Fin 5) (ε : K),
      eval (fun w ↦ (aP w).eval ε) (lowerA4 Q j) = ε ^ r j * (qA j).eval ε)
    (hB_ev : ∀ (j : Fin 5) (ε : K),
      eval (fun w ↦ (aP w).eval ε) (lowerB4 Q j) = ε ^ r j * (qB j).eval ε)
    (hα : ∀ j, (qA j).eval 0 ≠ 0) :
    Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i 0) *
        (Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i₀ 1) -
          Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i₀ 0)) =
      Q (limitUpper4 (fun w ↦ (aP w).eval 0) (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) i₀ 0) *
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
  let ubQ (k : Fin 5) : Polynomial K := homog4U_pl Q (uNQ 0 k) (uDQ 1 k)
  let uaQ (k : Fin 5) : Polynomial K := homog4U_pl Q (uNQ 1 k) (uDQ 0 k)
  let crossQ : Polynomial K := ubQ i * uaQ i₀ - ubQ i₀ * uaQ i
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
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pl k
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
        rw [((insertNth_eq_top5_iff k true v).mp hw5).2]; exact weight_insertNth_true_top4V_pl k
      simp only [hw5', show ¬(5 < 4) by decide, show (5 : ℕ) ≠ 4 by decide,
        ↓reduceIte, Polynomial.eval_one, one_mul, eval_C]
      exact (congrFun hcP ε).symm
  have hub_ev (k : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (upperB4 Q k) =
        (∏ v : Vertex 4, (slotS k v).eval ε) * (ubQ k).eval ε := by
    rw [upperB4, eval_homog4, eval_homog4U_pl,
      ← homog4_smul_slots_pl Q (fun v ↦ (slotS k v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
    · funext v; simpa using huD_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
  have hua_ev (k : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (upperA4 Q k) =
        (∏ v : Vertex 4, (slotS k v).eval ε) * (uaQ k).eval ε := by
    rw [upperA4, eval_homog4, eval_homog4U_pl,
      ← homog4_smul_slots_pl Q (fun v ↦ (slotS k v).eval ε)]
    congr 1
    · funext v; simpa using huN_ev 1 1 (funext fun _ ↦ Polynomial.eval_one) k ε v
    · funext v; simpa using huD_ev 0 0 (funext fun _ ↦ Polynomial.eval_zero) k ε v
  have hcrossQ_nz (ε : K) (hε : ε ≠ 0) : crossQ.eval ε = 0 := by
    have hc0 : eval (fun w ↦ (aP w).eval ε) (crossPoly4 Q i i₀) = 0 := by
      rw [hcross, map_zero]
    simp only [crossPoly4, map_sub, map_mul, hub_ev, hua_ev] at hc0
    have hSne (k : Fin 5) : (∏ v : Vertex 4, (slotS k v).eval ε) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ by
        dsimp only [slotS]; split_ifs
        · simp [pow_ne_zero _ hε]
        · simp
    have hfac : (∏ v : Vertex 4, (slotS i v).eval ε) * (∏ v : Vertex 4, (slotS i₀ v).eval ε) *
        crossQ.eval ε = 0 := by
      simp only [crossQ, Polynomial.eval_sub, Polynomial.eval_mul]
      linear_combination hc0
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hSne i) (hSne i₀))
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
      simp [uDQ, limitUpper4, weight_insertNth_true_top4V_pl k, hnT]
    · rw [hn v hvt]
      simp only [uNQ, uDQ, limitUpper4]
      rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
      · simp only [hw3, ↓reduceDIte, ↓reduceIte, Polynomial.eval_one, one_mul, ha₀]
      · simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, Polynomial.eval_neg, hz]
        exact (mul_div_cancel₀ _ (hα _)).symm
      · exact absurd ((insertNth_eq_top5_iff k true v).mp hw5).2 hvt
  have hubQ0 (k : Fin 5) :
      (ubQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) * Q (limitUpper4 a₀ z k 0) := by
    rw [eval_homog4U_pl]
    exact homog4_scaled hQ (hprof k 0 (fun v ↦ (uNQ 0 k v).eval 0) (fun _ _ ↦ rfl)
      (by simp [uNQ, weight_insertNth_true_top4V_pl k]))
  have huaQ0 (k : Fin 5) :
      (uaQ k).eval 0 = (∏ v : Vertex 4, (uDQ 1 k v).eval 0) *
        (Q (limitUpper4 a₀ z k 1) - Q (limitUpper4 a₀ z k 0)) := by
    have hsplit : (uaQ k).eval 0 =
        homog4 Q (update (fun v ↦ (uNQ 0 k v).eval 0) top4V 1)
          (fun v ↦ (uDQ 1 k v).eval 0) -
        (ubQ k).eval 0 := by
      rw [eval_homog4U_pl, eval_homog4U_pl]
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
          simp [uNQ, weight_insertNth_true_top4V_pl k]
        have hT_n0 : (uNQ 0 k top4V).eval 0 = 0 := by
          simp [uNQ, weight_insertNth_true_top4V_pl k]
        have hT_d1 : (uDQ 1 k top4V).eval 0 = 1 := by
          simp [uDQ, weight_insertNth_true_top4V_pl k]
        have hT_d0 : (uDQ 0 k top4V).eval 0 = 0 := by
          simp [uDQ, weight_insertNth_true_top4V_pl k]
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
  have hfac : (∏ v : Vertex 4, (uDQ 1 i v).eval 0) * (∏ v : Vertex 4, (uDQ 1 i₀ v).eval 0) *
      (Q (limitUpper4 a₀ z i 0) * (Q (limitUpper4 a₀ z i₀ 1) - Q (limitUpper4 a₀ z i₀ 0)) -
        Q (limitUpper4 a₀ z i₀ 0) * (Q (limitUpper4 a₀ z i 1) - Q (limitUpper4 a₀ z i 0))) = 0 := by
    linear_combination h0
  exact sub_eq_zero.mp
    ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (hscale_ne i) (hscale_ne i₀)))

end GeneralPathLimitPair

section PolePair

variable {K : Type*} [Field K]

private theorem eval_aeval_poly_pl {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K)
    (t : K) : (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem exists_linePoly_pl (F : MvPolynomial (Fin 4) K) (t : K) (u : Fin 4 → K) :
    ∃ q : Polynomial K, ∀ ε : K, eval (fun m ↦ t + ε * u m) F = q.eval ε := by
  refine ⟨aeval (fun m ↦ Polynomial.C t + Polynomial.C (u m) * Polynomial.X) F, fun ε ↦ ?_⟩
  rw [eval_aeval_poly_pl]
  refine congrArg (fun f ↦ eval f F) (funext fun m ↦ ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- **Limit of one cross identity at a pole triple along the path `x₀ + ε`.** Let `(x₀, x₁, x₂)`
be a pole triple, `a`, `b` the order-1 diagonal derivative vectors of `topA`, `topB` at `x₃` and
`α₃`, `β₃` the diagonal values of `topA P (x₀ + 1) x₁ x₂`, `topB P (x₀ + 1) x₁ x₂` at `x₃`. For
weight-3 directions `u` with `a · u⁽ʲ⁾ + α₃ ≠ 0` on every lower face, the limit values
`z j = −(b · u⁽ʲ⁾ + β₃)/(a · u⁽ʲ⁾ + α₃)` satisfy the cross identity of the upper faces `i`, `i₀`
for `topA`, `topB` at `(x₁, x₂, x₃)`. -/
theorem poleTriple_pair_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ : K} (hpole : PoleTriple P x₀ x₁ x₂) (x₃ : K)
    (i i₀ : Fin 5) (hcross : crossPoly4 (polyFn P) i i₀ = 0) (u : Edge5 → K)
    (hu : ∀ j : Fin 5,
      (∑ m : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m * u (edge5Of j m)) +
        eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) ≠ 0) :
    let z : Fin 5 → K := fun j ↦
      -((∑ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m * u (edge5Of j m)) +
          eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂)) /
        ((∑ m : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m * u (edge5Of j m)) +
          eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂))
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i₀.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (i₀.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  classical
  have hAMA := isMultiAffine_topA hMA x₀ x₁ x₂
  have hBMA := isMultiAffine_topB hMA x₀ x₁ x₂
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
    obtain ⟨q1, hq1⟩ := exists_linePoly_pl (topF (x₀ + 1)) x₃ (fun m ↦ u (edge5Of j m))
    obtain ⟨q0, hq0⟩ := exists_linePoly_pl (topF x₀) x₃ (fun m ↦ u (edge5Of j m))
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
  have hA_exp (j : Fin 5) : ∃ qA : Polynomial K,
      qA.eval 0 = (∑ m : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m * u (edge5Of j m)) +
        eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P (x₀ + ε) x₁ x₂) =
        ε ^ 1 * qA.eval ε :=
    hexp (fun c ↦ topA P c x₁ x₂) (eval_topA_bot_affine hMA x₁ x₂) hAMA hpole.1 j
  have hB_exp (j : Fin 5) : ∃ qB : Polynomial K,
      qB.eval 0 = (∑ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m * u (edge5Of j m)) +
        eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) ∧
      ∀ ε : K, eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P (x₀ + ε) x₁ x₂) =
        ε ^ 1 * qB.eval ε :=
    hexp (fun c ↦ topB P c x₁ x₂) (eval_topB_bot_affine hMA x₁ x₂) hBMA hpole.2 j
  exact crossPoly4_w3_limit_botPath_pair hMA i i₀ hcross (fun ε ↦ x₀ + ε) x₁ x₂ x₃ u 1
    (fun j ↦ (∑ m : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m * u (edge5Of j m)) +
      eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂))
    (fun j ↦ (∑ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m * u (edge5Of j m)) +
      eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂)) hu hA_exp hB_exp

end PolePair

section SlotProp

variable {K : Type*} [Field K]

/-- The top solve of `P` on the profile "bottom `x₁`, weight 1 `x₂`, weight 2 `x₃`, weight 3
free" does not depend on its `m`-th weight-3 value: `(topA, topB) P x₁ x₂ x₃` at `y` and at `y`
with slot `m` changed are proportional. -/
def TopSlotPropAt (P : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) (m : Fin 4) : Prop :=
  ∀ (y : Fin 4 → K) (c : K),
    eval (update y m c) (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) =
      eval y (topB P x₁ x₂ x₃) * eval (update y m c) (topA P x₁ x₂ x₃)

theorem TopPropAt.topSlotPropAt {P : MvPolynomial (Vertex 4) K} {x₁ x₂ x₃ : K}
    (h : TopPropAt P x₁ x₂ x₃) (m : Fin 4) : TopSlotPropAt P x₁ x₂ x₃ m :=
  fun y c ↦ h (update y m c) y

private theorem diagTaylor1Vec_eq_eval_update_pl {F : MvPolynomial (Fin 4) K}
    (hFMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) {x₃ : K} (hF0 : eval (fun _ ↦ x₃) F = 0)
    (m : Fin 4) :
    diagTaylor1Vec x₃ F m = eval (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1)) F := by
  classical
  have ha := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) (x₃ + 1)
  have hb := eval_update_of_degreeOf_le_one (hFMA m) (fun _ ↦ x₃) x₃
  have hupd : update (fun _ : Fin 4 ↦ x₃) m x₃ = fun _ ↦ x₃ := by
    funext k; by_cases hk : k = m <;> simp [hk]
  rw [hupd, hF0] at hb
  unfold diagTaylor1Vec
  linear_combination hb - ha

/-- If `topA`, `topB` vanish at the diagonal point `x₃` of the triple `(x₀, x₁, x₂)` and the top
solve at the triples `(x₀ + 1, x₁, x₂)` and `(x₀ + 2, x₁, x₂)` does not depend on slot `m`, then
`poleGradE P x₀ x₁ x₂ x₃ m = 0`. -/
theorem poleGradE_eq_zero_of_topSlotPropAt [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ x₃ : K}
    (hA0 : eval (fun _ ↦ x₃) (topA P x₀ x₁ x₂) = 0)
    (hB0 : eval (fun _ ↦ x₃) (topB P x₀ x₁ x₂) = 0) (m : Fin 4)
    (h1 : TopSlotPropAt P (x₀ + 1) x₁ x₂ m) (h2 : TopSlotPropAt P (x₀ + 2) x₁ x₂ m) :
    poleGradE P x₀ x₁ x₂ x₃ m = 0 := by
  classical
  obtain ⟨DA, EA, hA⟩ := eval_topA_bot_affine hMA x₁ x₂ (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1))
  obtain ⟨DB, EB, hB⟩ := eval_topB_bot_affine hMA x₁ x₂ (update (fun _ : Fin 4 ↦ x₃) m (x₃ + 1))
  obtain ⟨DA', EA', hA'⟩ := eval_topA_bot_affine hMA x₁ x₂ (fun _ ↦ x₃)
  obtain ⟨DB', EB', hB'⟩ := eval_topB_bot_affine hMA x₁ x₂ (fun _ ↦ x₃)
  have a0 := hA' x₀
  rw [hA0] at a0
  have b0 := hB' x₀
  rw [hB0] at b0
  have p1 := h1 (fun _ ↦ x₃) (x₃ + 1)
  have p2 := h2 (fun _ ↦ x₃) (x₃ + 1)
  rw [hA (x₀ + 1), hB (x₀ + 1), hA' (x₀ + 1), hB' (x₀ + 1)] at p1
  rw [hA (x₀ + 2), hB (x₀ + 2), hA' (x₀ + 2), hB' (x₀ + 2)] at p2
  unfold poleGradE
  rw [diagTaylor1Vec_eq_eval_update_pl (isMultiAffine_topB hMA x₀ x₁ x₂) hB0,
    diagTaylor1Vec_eq_eval_update_pl (isMultiAffine_topA hMA x₀ x₁ x₂) hA0,
    hA' (x₀ + 1), hB' (x₀ + 1), hA x₀, hB x₀]
  have hEA : EA' = -(x₀ * DA') := by linear_combination -a0
  have hEB : EB' = -(x₀ * DB') := by linear_combination -b0
  subst hEA hEB
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have hg : 2 * (((x₀ + 1) * DA' + -(x₀ * DA')) * (x₀ * DB + EB) -
      ((x₀ + 1) * DB' + -(x₀ * DB')) * (x₀ * DA + EA)) = 0 := by
    linear_combination 4 * p1 - p2
  exact (mul_eq_zero.mp hg).resolve_left h2ne

/-! ### The slot Wronskian -/

private def slotSub_pl (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval (fun k : Fin 4 ↦ if k = m then C c else X k) F

private theorem eval_slotSub_pl (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (slotSub_pl m c F) = eval (update y m c) F := by
  rw [slotSub_pl, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f F) (funext fun k ↦ ?_)
  by_cases hk : k = m
  · subst hk; simp
  · simp [hk]

private def slotWronskian_pl (m : Fin 4) (A B : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  slotSub_pl m 1 B * slotSub_pl m 0 A - slotSub_pl m 0 B * slotSub_pl m 1 A

private theorem slot_cross_pl {m : Fin 4} {A B : MvPolynomial (Fin 4) K} (hA : A.degreeOf m ≤ 1)
    (hB : B.degreeOf m ≤ 1) (y : Fin 4 → K) (c c' : K) :
    eval (update y m c) B * eval (update y m c') A -
        eval (update y m c') B * eval (update y m c) A =
      (c - c') * eval y (slotWronskian_pl m A B) := by
  have a1 := eval_update_of_degreeOf_le_one hA y c
  have a2 := eval_update_of_degreeOf_le_one hA y c'
  have a3 := eval_update_of_degreeOf_le_one hA y 1
  have b1 := eval_update_of_degreeOf_le_one hB y c
  have b2 := eval_update_of_degreeOf_le_one hB y c'
  have b3 := eval_update_of_degreeOf_le_one hB y 1
  simp only [slotWronskian_pl, map_sub, map_mul, eval_slotSub_pl]
  generalize eval (update y m c) A = Ac at a1 ⊢
  generalize eval (update y m c') A = Ac' at a2 ⊢
  generalize eval (update y m 1) A = A1 at a3 ⊢
  generalize eval (update y m c) B = Bc at b1 ⊢
  generalize eval (update y m c') B = Bc' at b2 ⊢
  generalize eval (update y m 1) B = B1 at b3 ⊢
  subst a1 a2 a3 b1 b2 b3
  ring

private theorem field_aux1_pl (c N L R : K) (hL : L ≠ 0) :
    c * N * R = c * (N / L) * (L * R) := by
  field_simp

private theorem field_aux3_pl (y e L : K) (he : e ≠ 0) (hL : L ≠ 0) :
    -(-(y * e) / L) / (e / L) = y := by
  field_simp

private theorem field_aux4_pl (N1 N2 D1 D2 : K) (h1 : D1 ≠ 0) (h2 : D2 ≠ 0) :
    -N1 / D1 - -N2 / D2 = (N2 * D1 - N1 * D2) / (D1 * D2) := by
  field_simp
  ring

private theorem face_cases_pl : ∀ (m : Fin 4) (j : Fin 5),
    j = m.castSucc ∨ j = m.succ ∨ ∃ m' : Fin 4, m' ≠ m ∧ j = m.succ.succAbove m' := by
  decide

private theorem castSucc_succAbove_of_ne_pl : ∀ (m m' : Fin 4), m' ≠ m →
    m.castSucc.succAbove m' = m.succ.succAbove m' := by
  decide

/-- **Slot lemma.** Let `(x₀, x₁, x₂)` be a pole triple whose order-1 vectors at `x₃` are
`a = a' ℓ`, `b = b' ℓ` with `α₃ b' − β₃ a' ≠ 0`. Let `m` be a slot and suppose that the five forms
`t_j = ℓ · u⁽ʲ⁾` take every value vector `T` with `T m = T (m+1) + ∑ κ k T (face of slot k)`
(`κ m = 0`, `∑ κ ≠ 0`; faces `m`, `m + 1` are the two upper faces that differ only in slot `m`).
Then the top solve on the profile `(x₁, x₂, x₃)` does not depend on slot `m`. -/
theorem topSlotPropAt_of_poleTriple_of_line [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x₀ x₁ x₂ : K} (hpole : PoleTriple P x₀ x₁ x₂) (x₃ : K) (m : Fin 4)
    (hcross : crossPoly4 (polyFn P) m.castSucc m.succ = 0) (ℓ κ : Fin 4 → K) (a' b' : K)
    (ha : ∀ n, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) n = a' * ℓ n)
    (hb : ∀ n, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) n = b' * ℓ n)
    (he : eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) * b' -
      eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) * a' ≠ 0)
    (hκm : κ m = 0) (hκ : ∑ k, κ k ≠ 0)
    (hC : ∀ T : Fin 5 → K, T m.castSucc = T m.succ + ∑ k, κ k * T (m.succ.succAbove k) →
      ∃ u : Edge5 → K, ∀ j : Fin 5, ∑ n, ℓ n * u (edge5Of j n) = T j) :
    TopSlotPropAt P x₁ x₂ x₃ m := by
  classical
  set A := topA P x₁ x₂ x₃ with hA_def
  set B := topB P x₁ x₂ x₃ with hB_def
  set α₃ := eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) with hα₃
  set β₃ := eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) with hβ₃
  have hAm : A.degreeOf m ≤ 1 := isMultiAffine_topA hMA x₁ x₂ x₃ m
  have hBm : B.degreeOf m ≤ 1 := isMultiAffine_topB hMA x₁ x₂ x₃ m
  -- the polynomial that cuts out the bad locus in the space of weight-3 values
  let Lp : Fin 4 → MvPolynomial (Fin 4) K := fun k ↦ C b' + C a' * X k
  let Np : Fin 4 → MvPolynomial (Fin 4) K := fun k ↦ -(C β₃ + C α₃ * X k)
  let δ : MvPolynomial (Fin 4) K := ∑ k, C (κ k) * Np k * ∏ l ∈ Finset.univ.erase k, Lp l
  let g : MvPolynomial (Fin 4) K := (∏ k, Lp k) * δ
  have hLev (y : Fin 4 → K) (k : Fin 4) : eval y (Lp k) = b' + a' * y k := by simp [Lp]
  have hNev (y : Fin 4 → K) (k : Fin 4) : eval y (Np k) = -(β₃ + α₃ * y k) := by simp [Np]
  have hδev (y : Fin 4 → K) (hL : ∀ k, b' + a' * y k ≠ 0) :
      eval y δ = (∑ k, κ k * (-(β₃ + α₃ * y k) / (b' + a' * y k))) * ∏ k, (b' + a' * y k) := by
    simp only [δ, map_sum, map_mul, map_prod, eval_C, hLev, hNev]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ b' + a' * y l) (Finset.mem_univ k)]
    exact field_aux1_pl _ _ _ _ (hL k)
  -- a point where `g ≠ 0`
  obtain ⟨ys, hys⟩ := Infinite.exists_notMem_finset ({-b' / a', -β₃ / α₃} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hys
  have hLs : b' + a' * ys ≠ 0 := by
    intro h0
    by_cases ha0 : a' = 0
    · apply he
      have hb0 : b' = 0 := by rw [ha0] at h0; simpa using h0
      rw [ha0, hb0]; ring
    · exact hys.1 (eq_div_of_mul_eq ha0 (by linear_combination h0))
  have hNs : β₃ + α₃ * ys ≠ 0 := by
    intro h0
    by_cases hα0 : α₃ = 0
    · apply he
      have hβ0 : β₃ = 0 := by rw [hα0] at h0; simpa using h0
      rw [hα0, hβ0]; ring
    · exact hys.2 (eq_div_of_mul_eq hα0 (by linear_combination h0))
  have hg : g ≠ 0 := by
    intro h0
    have hne : eval (fun _ : Fin 4 ↦ ys) g ≠ 0 := by
      rw [map_mul, map_prod, hδev _ (fun _ ↦ hLs)]
      simp only [hLev]
      rw [← Finset.sum_mul]
      have hP : (∏ _k : Fin 4, (b' + a' * ys)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hLs
      exact mul_ne_zero hP
        (mul_ne_zero (mul_ne_zero hκ (div_ne_zero (neg_ne_zero.mpr hNs) hLs)) hP)
    exact hne (by rw [h0, map_zero])
  have hΩ : slotWronskian_pl m A B = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun y hy ↦ ?_
    rw [map_mul, map_prod] at hy
    have hL : ∀ k, b' + a' * y k ≠ 0 := fun k ↦ by
      have := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hy) k (Finset.mem_univ k)
      rwa [hLev] at this
    have hδ := right_ne_zero_of_mul hy
    rw [hδev y hL] at hδ
    set τ : Fin 4 → K := fun k ↦ -(β₃ + α₃ * y k) / (b' + a' * y k) with hτ
    have hΔ : ∑ k, κ k * τ k ≠ 0 := left_ne_zero_of_mul hδ
    set Δ : K := ∑ k, κ k * τ k with hΔ_def
    have hDτ (k : Fin 4) : α₃ + a' * τ k = (α₃ * b' - β₃ * a') / (b' + a' * y k) := by
      have hk := hL k
      simp only [hτ]
      rw [eq_div_iff hk, add_mul, mul_assoc, div_mul_cancel₀ _ hk]
      ring
    have hNτ (k : Fin 4) : β₃ + b' * τ k = -(y k * (α₃ * b' - β₃ * a')) / (b' + a' * y k) := by
      have hk := hL k
      simp only [hτ]
      rw [eq_div_iff hk, add_mul, mul_assoc, div_mul_cancel₀ _ hk]
      ring
    obtain ⟨σ, hσ⟩ := Infinite.exists_notMem_finset ({-α₃ / a', -α₃ / a' - Δ} : Finset K)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    have ha0_of (t : K) (h0 : α₃ + a' * t = 0) : a' ≠ 0 := by
      intro ha0
      apply he
      have hα0 : α₃ = 0 := by rw [ha0] at h0; simpa using h0
      rw [ha0, hα0]; ring
    have hDσ : α₃ + a' * σ ≠ 0 := fun h0 ↦
      hσ.1 (eq_div_of_mul_eq (ha0_of _ h0) (by linear_combination h0))
    have hDσΔ : α₃ + a' * (σ + Δ) ≠ 0 := fun h0 ↦ by
      have ha0 := ha0_of _ h0
      apply hσ.2
      have : σ + Δ = -α₃ / a' := eq_div_of_mul_eq ha0 (by linear_combination h0)
      linear_combination this
    -- the value vector of the five forms
    let T : Fin 5 → K := Fin.insertNth m.succ σ (update τ m (σ + Δ))
    have hTsucc : T m.succ = σ := Fin.insertNth_apply_same _ _ _
    have hTabove (k : Fin 4) : T (m.succ.succAbove k) = update τ m (σ + Δ) k :=
      Fin.insertNth_apply_succAbove _ _ _ _
    have hTcast : T m.castSucc = σ + Δ := by
      rw [← Fin.succAbove_succ_self m, hTabove, update_self]
    have hTother (m' : Fin 4) (hm' : m' ≠ m) : T (m.succ.succAbove m') = τ m' := by
      rw [hTabove, update_of_ne hm']
    obtain ⟨u, hu⟩ := hC T (by
      rw [hTcast, hTsucc, hΔ_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hTabove]
      by_cases hk : k = m
      · subst hk; rw [hκm, zero_mul, zero_mul]
      · rw [update_of_ne hk])
    have hpa (j : Fin 5) :
        (∑ n : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) n * u (edge5Of j n)) = a' * T j := by
      rw [← hu j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [ha]; ring
    have hpb (j : Fin 5) :
        (∑ n : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) n * u (edge5Of j n)) = b' * T j := by
      rw [← hu j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [hb]; ring
    have hadm : ∀ j : Fin 5,
        (∑ n : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) n * u (edge5Of j n)) + α₃ ≠ 0 := by
      intro j
      rw [hpa, add_comm]
      rcases face_cases_pl m j with rfl | rfl | ⟨m', hm', rfl⟩
      · rw [hTcast]; exact hDσΔ
      · rw [hTsucc]; exact hDσ
      · rw [hTother m' hm', hDτ]; exact div_ne_zero he (hL m')
    have hlim := poleTriple_pair_cross hMA hpole x₃ m.castSucc m.succ hcross u hadm
    dsimp only at hlim
    simp only [hpa, hpb] at hlim
    have hz_other (m' : Fin 4) (hm' : m' ≠ m) :
        -(b' * T (m.succ.succAbove m') + β₃) / (a' * T (m.succ.succAbove m') + α₃) = y m' := by
      rw [hTother m' hm', add_comm (b' * τ m'), add_comm (a' * τ m'), hNτ, hDτ]
      exact field_aux3_pl _ _ _ he (hL m')
    have hpt1 : (fun m' ↦ -(b' * T (m.castSucc.succAbove m') + β₃) /
        (a' * T (m.castSucc.succAbove m') + α₃)) =
        update y m (-(b' * σ + β₃) / (a' * σ + α₃)) := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'; rw [update_self, Fin.succAbove_castSucc_self, hTsucc]
      · rw [update_of_ne hm', castSucc_succAbove_of_ne_pl m m' hm', hz_other m' hm']
    have hpt2 : (fun m' ↦ -(b' * T (m.succ.succAbove m') + β₃) /
        (a' * T (m.succ.succAbove m') + α₃)) =
        update y m (-(b' * (σ + Δ) + β₃) / (a' * (σ + Δ) + α₃)) := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'; rw [update_self, Fin.succAbove_succ_self, hTcast]
      · rw [update_of_ne hm', hz_other m' hm']
    rw [hpt1, hpt2] at hlim
    have hW := slot_cross_pl hAm hBm y (-(b' * σ + β₃) / (a' * σ + α₃))
      (-(b' * (σ + Δ) + β₃) / (a' * (σ + Δ) + α₃))
    rw [sub_eq_zero.mpr hlim] at hW
    have hD1 : a' * σ + α₃ ≠ 0 := by rwa [add_comm]
    have hD2 : a' * (σ + Δ) + α₃ ≠ 0 := by rwa [add_comm]
    have hcc : -(b' * σ + β₃) / (a' * σ + α₃) - -(b' * (σ + Δ) + β₃) / (a' * (σ + Δ) + α₃) ≠ 0 := by
      rw [field_aux4_pl _ _ _ _ hD1 hD2,
        show (b' * (σ + Δ) + β₃) * (a' * σ + α₃) - (b' * σ + β₃) * (a' * (σ + Δ) + α₃) =
          Δ * (α₃ * b' - β₃ * a') by ring]
      exact div_ne_zero (mul_ne_zero hΔ he) (mul_ne_zero hD1 hD2)
    exact (mul_eq_zero.mp hW.symm).resolve_left hcc
  intro y c
  have hW := slot_cross_pl hAm hBm y c (y m)
  rw [hΩ, map_zero, mul_zero, update_eq_self] at hW
  exact sub_eq_zero.mp hW

end SlotProp

section Density

variable {K : Type*} [Field K]

/-- Clearing the denominator of the substitution `x₀ = num / den` in a polynomial in
`(x₀, x₁, x₂, x₃)`; the new variables are `p = (x₁, x₂, x₃, t₀)`. -/
private theorem exists_clear_den_pl (M num den : MvPolynomial (Fin 4) K) :
    ∃ (N : MvPolynomial (Fin 4) K) (D : ℕ), ∀ p : Fin 4 → K, eval p den ≠ 0 →
      eval p N = eval p den ^ D * eval ![eval p num / eval p den, p 0, p 1, p 2] M := by
  induction M using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun p _ ↦ by simp⟩
  | add M₁ M₂ h₁ h₂ =>
    obtain ⟨N₁, D₁, h₁⟩ := h₁
    obtain ⟨N₂, D₂, h₂⟩ := h₂
    refine ⟨N₁ * den ^ D₂ + N₂ * den ^ D₁, D₁ + D₂, fun p hp ↦ ?_⟩
    simp only [map_add, map_mul, map_pow, h₁ p hp, h₂ p hp]
    ring
  | mul_X M i ih =>
    obtain ⟨N, D, h⟩ := ih
    refine ⟨N * (![num, X 0 * den, X 1 * den, X 2 * den] : Fin 4 → MvPolynomial (Fin 4) K) i,
      D + 1, fun p hp ↦ ?_⟩
    rw [map_mul, h p hp, map_mul, eval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, eval_X]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, map_mul, eval_X]
      ring
    · simp only [Fin.reduceFinMk, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, map_mul, eval_X]
      ring

/-- A polynomial in `(m₀, m₁, m₂)`, read at `(p 0, p 1, p 3)`. -/
private def liftT_pl (G : MvPolynomial (Fin 3) K) : MvPolynomial (Fin 4) K :=
  aeval (![X 0, X 1, X 3] : Fin 3 → MvPolynomial (Fin 4) K) G

private theorem eval_liftT_pl (G : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (liftT_pl G) = eval ![p 0, p 1, p 3] G := by
  rw [liftT_pl, GlobalO1LevelIdeal.eval_aeval_eq]
  exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by fin_cases i <;> simp)

/-- `topB P x₁ x₂ x₃ (y) · topA P x₁ x₂ x₃ (w) − topB (w) · topA (y)` as a polynomial in
`p = (x₁, x₂, x₃, t₀)` (it does not involve `t₀`). -/
private def topPropPoly_pl (P : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K) :
    MvPolynomial (Fin 4) K :=
  let s (v : Fin 4 → K) : Fin 3 ⊕ Fin 4 → MvPolynomial (Fin 4) K :=
    Sum.elim (fun j : Fin 3 ↦ X j.castSucc) (fun m ↦ C (v m))
  aeval (s y) (topBPoly P) * aeval (s w) (topAPoly P) -
    aeval (s w) (topBPoly P) * aeval (s y) (topAPoly P)

private theorem eval_topPropPoly_pl (P : MvPolynomial (Vertex 4) K) (y w : Fin 4 → K)
    (p : Fin 4 → K) :
    eval p (topPropPoly_pl P y w) =
      eval y (topB P (p 0) (p 1) (p 2)) * eval w (topA P (p 0) (p 1) (p 2)) -
      eval w (topB P (p 0) (p 1) (p 2)) * eval y (topA P (p 0) (p 1) (p 2)) := by
  have hs (v : Fin 4 → K) (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) :
      eval p (aeval (Sum.elim (fun j : Fin 3 ↦ (X j.castSucc : MvPolynomial (Fin 4) K))
        (fun m ↦ C (v m))) R) = eval (Sum.elim ![p 0, p 1, p 2] v) R := by
    rw [eval_aeval_eq]
    refine congrArg (fun f ↦ eval f R) (funext fun i ↦ ?_)
    cases i with
    | inl j => fin_cases j <;> simp
    | inr m => simp
  simp only [topPropPoly_pl, map_sub, map_mul, hs, eval_topAPoly, eval_topBPoly]
  rfl

/-- **Density over the generic pole family.** Let `M` be a polynomial in `(x₀, x₁, x₂, x₃)` and
`T` a polynomial in `p = (x₁, x₂, x₃, t₀)` such that `T(p) = 0` whenever `(x₀, p 0, p 1)` is a
generic pole triple with `M(x₀, p 0, p 1, p 2) ≠ 0`. If `M` is nonzero at one generic pole triple,
then `T = 0`. -/
private theorem eq_zero_of_genericPole_density_pl [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (M T : MvPolynomial (Fin 4) K)
    (hM : ∀ (x₀ : K) (p : Fin 4 → K), GenericPoleTriple P x₀ (p 0) (p 1) →
      eval ![x₀, p 0, p 1, p 2] M ≠ 0 → eval p T = 0)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂)
    (hne : eval ![x₀, x₁, x₂, x₃] M ≠ 0) : T = 0 := by
  obtain ⟨t₀, hα0, hx0⟩ := hgen
  set den : MvPolynomial (Fin 4) K := liftT_pl (allDegAlpha P) with hden
  set num : MvPolynomial (Fin 4) K := -liftT_pl (allDegGamma P) with hnum
  obtain ⟨N, D, hN⟩ := exists_clear_den_pl M num den
  have hg : N * den ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval ![x₁, x₂, x₃, t₀]) h0
    have hd : eval ![x₁, x₂, x₃, t₀] den = eval ![x₁, x₂, t₀] (allDegAlpha P) := by
      rw [hden, eval_liftT_pl]; rfl
    have hn : eval ![x₁, x₂, x₃, t₀] num = -eval ![x₁, x₂, t₀] (allDegGamma P) := by
      rw [hnum, map_neg, eval_liftT_pl]; rfl
    have hx : eval ![x₁, x₂, x₃, t₀] num / eval ![x₁, x₂, x₃, t₀] den = x₀ := by
      rw [hn, hd, div_eq_iff hα0]
      linear_combination -hx0
    rw [map_mul, map_zero, hN _ (by rw [hd]; exact hα0), hx, hd] at hev
    have h3 : (![x₀, (![x₁, x₂, x₃, t₀] : Fin 4 → K) 0, (![x₁, x₂, x₃, t₀] : Fin 4 → K) 1,
        (![x₁, x₂, x₃, t₀] : Fin 4 → K) 2] : Fin 4 → K) = ![x₀, x₁, x₂, x₃] := rfl
    rw [h3] at hev
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero D hα0) hne) hα0 hev
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun a ha ↦ ?_
  rw [map_mul] at ha
  have hda : eval a den ≠ 0 := right_ne_zero_of_mul ha
  have hNa : eval a N ≠ 0 := left_ne_zero_of_mul ha
  rw [hN a hda] at hNa
  have hMa := right_ne_zero_of_mul hNa
  have hd : eval a den = eval ![a 0, a 1, a 3] (allDegAlpha P) := by rw [hden, eval_liftT_pl]
  have hn : eval a num = -eval ![a 0, a 1, a 3] (allDegGamma P) := by
    rw [hnum, map_neg, eval_liftT_pl]
  have hgen : GenericPoleTriple P (eval a num / eval a den) (a 0) (a 1) := by
    refine ⟨a 3, by rw [← hd]; exact hda, ?_⟩
    rw [← hd, div_mul_cancel₀ _ hda, hn]
    ring
  exact hM _ a hgen hMa

/-- **Density step for one slot.** If `TopSlotPropAt P x₁ x₂ x₃ m` holds at every generic pole
triple `(x₀, x₁, x₂)` and every `x₃` with `M(x₀, x₁, x₂, x₃) ≠ 0`, and `M` is nonzero at one such
point, then `TopSlotPropAt P p q r m` holds at every triple. -/
theorem topSlotPropAt_all_of_genericPole [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (m : Fin 4) (M : MvPolynomial (Fin 4) K)
    (hM : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ m)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂)
    (hne : eval ![x₀, x₁, x₂, x₃] M ≠ 0) (p q r : K) : TopSlotPropAt P p q r m := by
  intro y c
  have hT : topPropPoly_pl P (update y m c) y = 0 :=
    eq_zero_of_genericPole_density_pl M _ (fun z₀ a hg hMa ↦ by
      rw [eval_topPropPoly_pl]
      exact sub_eq_zero.mpr (hM _ _ _ _ hg hMa y c)) hgen hne
  have hev := congrArg (MvPolynomial.eval ![p, q, r, 0]) hT
  rw [eval_topPropPoly_pl, map_zero] at hev
  exact sub_eq_zero.mp hev

/-! ### `poleGradE` as a polynomial in `(x₀, x₁, x₂, x₃)` -/

private def diagShiftPoly_pl (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) : MvPolynomial (Fin 4) K :=
  aeval (Sum.elim (![X 0 + 1, X 1, X 2] : Fin 3 → MvPolynomial (Fin 4) K) (fun _ ↦ X 3)) R

private theorem eval_diagShiftPoly_pl (R : MvPolynomial (Fin 3 ⊕ Fin 4) K) (x : Fin 4 → K) :
    eval x (diagShiftPoly_pl R) = eval (Sum.elim ![x 0 + 1, x 1, x 2] (fun _ ↦ x 3)) R := by
  rw [diagShiftPoly_pl, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f R) (funext fun i ↦ ?_)
  cases i with
  | inl j => fin_cases j <;> simp
  | inr m => simp

private def poleGradEPoly_pl (P : MvPolynomial (Vertex 4) K) (m : Fin 4) : MvPolynomial (Fin 4) K :=
  diagShiftPoly_pl (topAPoly P) * topBDiagDerivPoly P m -
    diagShiftPoly_pl (topBPoly P) * topADiagDerivPoly P m

private theorem eval_poleGradEPoly_pl (P : MvPolynomial (Vertex 4) K) (m : Fin 4)
    (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (poleGradEPoly_pl P m) = poleGradE P y₀ y₁ y₂ y₃ m := by
  simp only [poleGradEPoly_pl, map_sub, map_mul, eval_diagShiftPoly_pl, eval_topAPoly,
    eval_topBPoly, eval_topADiagDerivPoly, eval_topBDiagDerivPoly]
  rfl

/-- **Slot elimination.** Let `P` be multiaffine with `Δ = 0` and `W₀(REV P) = 0`. If
`poleGradE P x₀ x₁ x₂ x₃ m ≠ 0` at a generic pole triple always gives `TopSlotPropAt P x₁ x₂ x₃ m`,
then `poleGradE P x₀ x₁ x₂ x₃ m = 0` at every generic pole triple and every `x₃`. -/
theorem poleGradE_slot_eq_zero_of_genericPoleTriple [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (m : Fin 4)
    (h : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → poleGradE P x₀ x₁ x₂ x₃ m ≠ 0 →
      TopSlotPropAt P x₁ x₂ x₃ m)
    {x₀ x₁ x₂ : K} (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) :
    poleGradE P x₀ x₁ x₂ x₃ m = 0 := by
  by_contra hne
  have hall := topSlotPropAt_all_of_genericPole m (poleGradEPoly_pl P m)
    (fun y₀ y₁ y₂ y₃ hg hn ↦ h y₀ y₁ y₂ y₃ hg (by rwa [eval_poleGradEPoly_pl] at hn)) hgen
    (x₃ := x₃) (by rwa [eval_poleGradEPoly_pl])
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen
  exact hne (poleGradE_eq_zero_of_topSlotPropAt hMA (hpole.1 x₃) (hpole.2 x₃) m
    (hall _ _ _) (hall _ _ _))

end Density

section FaceLines

variable {K : Type*} [Field K]

/-- The five forms `ℓ · u⁽ʲ⁾` for a direction `u` given by a table `U` on pairs. -/
private theorem sum_edge_pl (ℓ : Fin 4 → K) (U : Fin 5 → Fin 5 → K) (j : Fin 5) :
    ∑ n, ℓ n * (fun e : Edge5 ↦ U e.1.1 e.1.2) (edge5Of j n) =
      (![ℓ 0 * U 0 1 + ℓ 1 * U 0 2 + ℓ 2 * U 0 3 + ℓ 3 * U 0 4,
         ℓ 0 * U 0 1 + ℓ 1 * U 1 2 + ℓ 2 * U 1 3 + ℓ 3 * U 1 4,
         ℓ 0 * U 0 2 + ℓ 1 * U 1 2 + ℓ 2 * U 2 3 + ℓ 3 * U 2 4,
         ℓ 0 * U 0 3 + ℓ 1 * U 1 3 + ℓ 2 * U 2 3 + ℓ 3 * U 3 4,
         ℓ 0 * U 0 4 + ℓ 1 * U 1 4 + ℓ 2 * U 2 4 + ℓ 3 * U 3 4] : Fin 5 → K) j := by
  rw [Fin.sum_univ_four]
  fin_cases j <;> rfl

/-- Line `(1,−1,0,0)`: the forms satisfy only `t₀ − t₁ + t₂ = 0`. -/
private theorem lineWitness1_pl (T : Fin 5 → K) (h : T 0 = T 1 - T 2) :
    ∃ u : Edge5 → K, ∀ j : Fin 5,
      ∑ n, (![1, -1, 0, 0] : Fin 4 → K) n * u (edge5Of j n) = T j := by
  refine ⟨fun e ↦ (![![0, T 1, T 2, T 3, T 4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]] : Fin 5 → Fin 5 → K) e.1.1 e.1.2, fun j ↦ ?_⟩
  refine (sum_edge_pl _ _ j).trans ?_
  fin_cases j <;> first | (simp; done) | (simp; linear_combination -h)

/-- Line `(1,−1,1,−1)`: the forms satisfy only `t₀ − t₁ + t₂ − t₃ + t₄ = 0`. -/
private theorem lineWitness4_pl (T : Fin 5 → K) (h : T 0 = T 1 - T 2 + T 3 - T 4) :
    ∃ u : Edge5 → K, ∀ j : Fin 5,
      ∑ n, (![1, -1, 1, -1] : Fin 4 → K) n * u (edge5Of j n) = T j := by
  refine ⟨fun e ↦ (![![0, T 1, T 2, T 3, T 4], ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]] : Fin 5 → Fin 5 → K) e.1.1 e.1.2, fun j ↦ ?_⟩
  refine (sum_edge_pl _ _ j).trans ?_
  fin_cases j <;> first | (simp; done) | (simp; linear_combination -h)

/-- Line `(0,1,−1,0)`: the forms satisfy only `t₁ − t₂ + t₃ = 0`. -/
private theorem lineWitness2_pl (T : Fin 5 → K) (h : T 1 = T 2 - T 3) :
    ∃ u : Edge5 → K, ∀ j : Fin 5,
      ∑ n, (![0, 1, -1, 0] : Fin 4 → K) n * u (edge5Of j n) = T j := by
  refine ⟨fun e ↦ (![![0, 0, T 0, 0, 0], ![0, 0, T 2, T 3, T 4], ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0], ![0, 0, 0, 0, 0]] : Fin 5 → Fin 5 → K) e.1.1 e.1.2, fun j ↦ ?_⟩
  refine (sum_edge_pl _ _ j).trans ?_
  fin_cases j <;> first | (simp; done) | (simp; linear_combination -h)

/-- Line `(0,0,−1,1)`: the forms satisfy only `t₂ − t₃ + t₄ = 0`. -/
private theorem lineWitness3_pl (T : Fin 5 → K) (h : T 3 = T 4 + T 2) :
    ∃ u : Edge5 → K, ∀ j : Fin 5,
      ∑ n, (![0, 0, -1, 1] : Fin 4 → K) n * u (edge5Of j n) = T j := by
  refine ⟨fun e ↦ (![![0, 0, 0, 0, T 0], ![0, 0, 0, 0, T 1], ![0, 0, 0, 0, T 2],
    ![0, 0, 0, 0, T 4 + T 2], ![0, 0, 0, 0, 0]] : Fin 5 → Fin 5 → K) e.1.1 e.1.2, fun j ↦ ?_⟩
  refine (sum_edge_pl _ _ j).trans ?_
  fin_cases j <;> first | (simp; done) | (simp; linear_combination -h)

/-- The slot lemma at a generic pole triple, from a normalized line vector `ℓ` of `poleGradE`. -/
private theorem topSlotPropAt_of_line_pl [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) (m : Fin 4)
    (hEm : poleGradE P x₀ x₁ x₂ x₃ m ≠ 0) (ℓ κ : Fin 4 → K)
    (hℓ : ∀ n, poleGradE P x₀ x₁ x₂ x₃ n = poleGradE P x₀ x₁ x₂ x₃ m * ℓ n)
    (hκm : κ m = 0) (hκ : ∑ k, κ k ≠ 0)
    (hC : ∀ T : Fin 5 → K, T m.castSucc = T m.succ + ∑ k, κ k * T (m.succ.succAbove k) →
      ∃ u : Edge5 → K, ∀ j : Fin 5, ∑ n, ℓ n * u (edge5Of j n) = T j) :
    TopSlotPropAt P x₁ x₂ x₃ m := by
  have hmin := diagTaylor1Vec_minor_eq_zero_of_genericPoleTriple hMA (fun i ↦ hcross i 0) hΔ hW0R
    hgen x₃
  refine topSlotPropAt_of_poleTriple_of_line hMA (poleTriple_of_genericPoleTriple hMA hΔ hW0R hgen)
    x₃ m (hcross _ _) ℓ κ (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m)
    (diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m) (fun n ↦ ?_) (fun n ↦ ?_) hEm hκm hκ hC
  · apply mul_right_cancel₀ hEm
    have h1 := hℓ n
    have h2 := hmin n m
    unfold poleGradE at h1 ⊢
    linear_combination eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) * h2 +
      diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m * h1
  · apply mul_right_cancel₀ hEm
    have h1 := hℓ n
    have h2 := hmin n m
    unfold poleGradE at h1 ⊢
    linear_combination eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) * h2 +
      diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m * h1

/-- **The weight-3 gradient vanishes at generic pole triples.** Let `P` be multiaffine with
vanishing cross polynomials, `Δ = 0` and `W₀(REV P) = 0`. At every generic pole triple
`(x₀, x₁, x₂)` and every `x₃`, `poleGradE P x₀ x₁ x₂ x₃ = 0`: the weight-3 part of the gradient of
`P` vanishes at the layered point `(ψ(x₁, x₂), x₁, x₂, x₃, φ)`. -/
theorem poleGradE_eq_zero_of_genericPoleTriple [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple P x₀ x₁ x₂) (x₃ : K) (m : Fin 4) :
    poleGradE P x₀ x₁ x₂ x₃ m = 0 := by
  have hstrata (y₀ y₁ y₂ y₃ : K) (hg : GenericPoleTriple P y₀ y₁ y₂) :=
    poleGradE_strata_of_genericPoleTriple hMA (fun i ↦ hcross i 0) hΔ hW0R hg y₃
  -- slot 0: lines `(1,−1,0,0)` and `(1,−1,1,−1)`
  have h0 : ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ → poleGradE P y₀ y₁ y₂ y₃ 0 = 0 := by
    intro y₀ y₁ y₂ y₃ hg
    refine poleGradE_slot_eq_zero_of_genericPoleTriple hMA hΔ hW0R 0
      (fun z₀ z₁ z₂ z₃ hz hne ↦ ?_) hg y₃
    rcases hstrata z₀ z₁ z₂ z₃ hz with h | h | h | h
    · exact topSlotPropAt_of_line_pl hMA hcross hΔ hW0R hz z₃ 0 hne ![1, -1, 0, 0] ![0, -1, 0, 0]
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h.2.2]) (by simp)
        (by simp [Fin.sum_univ_four])
        (fun T hT ↦ lineWitness1_pl T (by
          rw [Fin.sum_univ_four] at hT
          have h' : T 0 = T 1 + ((0 : K) * T 0 + (-1) * T 2 + 0 * T 3 + 0 * T 4) := hT
          linear_combination h'))
    · exact absurd h.1 hne
    · exact absurd h.1 hne
    · exact topSlotPropAt_of_line_pl hMA hcross hΔ hW0R hz z₃ 0 hne ![1, -1, 1, -1] ![0, -1, 1, -1]
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h.2.2]) (by simp)
        (by simp [Fin.sum_univ_four])
        (fun T hT ↦ lineWitness4_pl T (by
          rw [Fin.sum_univ_four] at hT
          have h' : T 0 = T 1 + ((0 : K) * T 0 + (-1) * T 2 + 1 * T 3 + (-1) * T 4) := hT
          linear_combination h'))
  -- slot 3: line `(0,0,1,−1)`
  have h3 : ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ → poleGradE P y₀ y₁ y₂ y₃ 3 = 0 := by
    intro y₀ y₁ y₂ y₃ hg
    refine poleGradE_slot_eq_zero_of_genericPoleTriple hMA hΔ hW0R 3
      (fun z₀ z₁ z₂ z₃ hz hne ↦ ?_) hg y₃
    rcases hstrata z₀ z₁ z₂ z₃ hz with h | h | h | h
    · exact absurd h.2.2 hne
    · exact absurd h.2.2 hne
    · have h2 : poleGradE P z₀ z₁ z₂ z₃ 2 = -poleGradE P z₀ z₁ z₂ z₃ 3 := by
        linear_combination h.2.2
      exact topSlotPropAt_of_line_pl hMA hcross hΔ hW0R hz z₃ 3 hne ![0, 0, -1, 1] ![0, 0, 1, 0]
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h2]) (by simp)
        (by simp [Fin.sum_univ_four])
        (fun T hT ↦ lineWitness3_pl T (by
          rw [Fin.sum_univ_four] at hT
          have h' : T 3 = T 4 + ((0 : K) * T 0 + 0 * T 1 + 1 * T 2 + 0 * T 3) := hT
          linear_combination h'))
    · exact absurd (by rw [h.2.2, h0 z₀ z₁ z₂ z₃ hz, neg_zero]) hne
  -- slot 1: line `(0,1,−1,0)`
  have h1 : ∀ y₀ y₁ y₂ y₃ : K, GenericPoleTriple P y₀ y₁ y₂ → poleGradE P y₀ y₁ y₂ y₃ 1 = 0 := by
    intro y₀ y₁ y₂ y₃ hg
    refine poleGradE_slot_eq_zero_of_genericPoleTriple hMA hΔ hW0R 1
      (fun z₀ z₁ z₂ z₃ hz hne ↦ ?_) hg y₃
    rcases hstrata z₀ z₁ z₂ z₃ hz with h | h | h | h
    · exact absurd (by rw [h.1, h0 z₀ z₁ z₂ z₃ hz, neg_zero]) hne
    · exact topSlotPropAt_of_line_pl hMA hcross hΔ hW0R hz z₃ 1 hne ![0, 1, -1, 0] ![0, 0, -1, 0]
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h.2.2]) (by simp)
        (by simp [Fin.sum_univ_four])
        (fun T hT ↦ lineWitness2_pl T (by
          rw [Fin.sum_univ_four] at hT
          have h' : T 1 = T 2 + ((0 : K) * T 0 + 0 * T 1 + (-1) * T 3 + 0 * T 4) := hT
          linear_combination h'))
    · exact absurd h.2.1 hne
    · exact absurd (by rw [h.1, h0 z₀ z₁ z₂ z₃ hz, neg_zero]) hne
  have hE0 := h0 x₀ x₁ x₂ x₃ hgen
  have hE1 := h1 x₀ x₁ x₂ x₃ hgen
  have hE3 := h3 x₀ x₁ x₂ x₃ hgen
  have hE2 : poleGradE P x₀ x₁ x₂ x₃ 2 = 0 := by
    rcases hstrata x₀ x₁ x₂ x₃ hgen with h | h | h | h
    · exact h.2.1
    · rw [h.2.1, hE1, neg_zero]
    · linear_combination h.2.2 - hE3
    · rw [h.2.1, hE0]
  fin_cases m
  · exact hE0
  · exact hE1
  · exact hE2
  · exact hE3

end FaceLines

section FaceForms

variable {K : Type*} [Field K]

/-- From a line witness for the normalized vector `ℓ` to the forms of `a = c ℓ` shifted by the
bottom term `α₃ s₀`. -/
private theorem faceForms_of_lineWitness_pl (a ℓ : Fin 4 → K) (c α₃ s₀ : K) (hc : c ≠ 0)
    (ha : ∀ n, a n = c * ℓ n) (T : Fin 5 → K)
    (hw : ∃ u : Edge5 → K, ∀ j : Fin 5,
      ∑ n, ℓ n * u (edge5Of j n) = (T j - α₃ * s₀) / c) :
    ∃ (s₀ : K) (u : Edge5 → K), ∀ j : Fin 5, α₃ * s₀ + ∑ n, a n * u (edge5Of j n) = T j := by
  obtain ⟨u, hu⟩ := hw
  refine ⟨s₀, u, fun j ↦ ?_⟩
  have h1 : ∑ n, a n * u (edge5Of j n) = c * ∑ n, ℓ n * u (edge5Of j n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [ha]; ring
  rw [h1, hu j, mul_div_cancel₀ _ hc]
  ring

/-- **The five forms `α₃ s₀ + a · u⁽ʲ⁾` are independent.** For a zero-sum vector `a ≠ 0` and
`α₃ ≠ 0`, every `T ∈ K⁵` is the value vector of the five forms `α₃ s₀ + a · u⁽ʲ⁾` in the bottom
entry `s₀` and the ten weight-3 entries `u`. Off the four face lines a nonzero face minor is
inverted (with `s₀ = 0`); on a face line the single relation of the forms `a · u⁽ʲ⁾` has
coefficient sum `1`, and `s₀` is chosen to satisfy it. -/
theorem exists_bot_w3_faceForms_eq (a : Fin 4 → K) (hsum : a 0 + a 1 + a 2 + a 3 = 0)
    (ha : ∃ m, a m ≠ 0) {α₃ : K} (hα : α₃ ≠ 0) (T : Fin 5 → K) :
    ∃ (s₀ : K) (u : Edge5 → K), ∀ j : Fin 5, α₃ * s₀ + ∑ n, a n * u (edge5Of j n) = T j := by
  classical
  by_cases hdet : ∀ ι : Fin 5 → Edge5, (Matrix.of fun j k : Fin 5 ↦ faceVec a j (ι k)).det = 0
  · obtain ⟨m, hm⟩ := ha
    rcases faceDet_classification a hsum hdet with h | h | h | h
    · -- line `(1,−1,0,0)`
      have h0 : a 0 ≠ 0 := fun h0 ↦ hm (by
        fin_cases m
        · exact h0
        · change a 1 = 0; rw [h.1, h0, neg_zero]
        · exact h.2.1
        · exact h.2.2)
      refine faceForms_of_lineWitness_pl a ![1, -1, 0, 0] (a 0) α₃ ((T 0 - T 1 + T 2) / α₃) h0
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h.2.2]) T (lineWitness1_pl _ ?_)
      field_simp
      ring
    · -- line `(0,1,−1,0)`
      have h1 : a 1 ≠ 0 := fun h1 ↦ hm (by
        fin_cases m
        · exact h.1
        · exact h1
        · change a 2 = 0; rw [h.2.1, h1, neg_zero]
        · exact h.2.2)
      refine faceForms_of_lineWitness_pl a ![0, 1, -1, 0] (a 1) α₃ ((T 1 - T 2 + T 3) / α₃) h1
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h.2.2]) T (lineWitness2_pl _ ?_)
      field_simp
      ring
    · -- line `(0,0,1,−1)`
      have h3 : a 3 ≠ 0 := fun h3 ↦ hm (by
        fin_cases m
        · exact h.1
        · exact h.2.1
        · change a 2 = 0; linear_combination h.2.2 - h3
        · exact h3)
      have h2 : a 2 = -a 3 := by linear_combination h.2.2
      refine faceForms_of_lineWitness_pl a ![0, 0, -1, 1] (a 3) α₃ ((T 2 - T 3 + T 4) / α₃) h3
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h2]) T (lineWitness3_pl _ ?_)
      field_simp
      ring
    · -- line `(1,−1,1,−1)`
      have h0 : a 0 ≠ 0 := fun h0 ↦ hm (by
        fin_cases m
        · exact h0
        · change a 1 = 0; rw [h.1, h0, neg_zero]
        · change a 2 = 0; rw [h.2.1, h0]
        · change a 3 = 0; rw [h.2.2, h0, neg_zero])
      refine faceForms_of_lineWitness_pl a ![1, -1, 1, -1] (a 0) α₃
        ((T 0 - T 1 + T 2 - T 3 + T 4) / α₃) h0
        (fun n ↦ by fin_cases n <;> simp [h.1, h.2.1, h.2.2]) T (lineWitness4_pl _ ?_)
      field_simp
      ring
  · push Not at hdet
    obtain ⟨ι, hι⟩ := hdet
    set M : Matrix (Fin 5) (Fin 5) K := Matrix.of fun j k : Fin 5 ↦ faceVec a j (ι k) with hM
    set x : Fin 5 → K := M⁻¹.mulVec T with hx
    have hMx : M.mulVec x = T := by
      rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hι),
        Matrix.one_mulVec]
    refine ⟨0, fun e ↦ ∑ k : Fin 5, if ι k = e then x k else 0, fun j ↦ ?_⟩
    have hs := sum_faceVec_mul a j (fun e ↦ ∑ k : Fin 5, if ι k = e then x k else 0)
    rw [mul_zero, zero_add]
    refine hs.symm.trans ?_
    have hj := congrFun hMx j
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply] at hj
    rw [← hj]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single (ι k)]
    · simp
    · intro e _ he; simp [Ne.symm he]
    · intro h; exact absurd (Finset.mem_univ _) h

end FaceForms

section FirstOrder

variable {K : Type*} [Field K]

/-- The restriction of a polynomial to a line, with its value and its derivative at `ε = 0`. -/
private theorem exists_lineDeriv_pl {σ : Type*} [Fintype σ] [DecidableEq σ]
    (F : MvPolynomial σ K) (w d : σ → K) :
    ∃ q : Polynomial K, (∀ ε : K, eval (fun v ↦ w v + ε * d v) F = eval w F + ε * q.eval ε) ∧
      q.eval 0 = ∑ v, d v * eval w (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun ε ↦ by simp, by simp⟩
  | add p₁ p₂ h₁ h₂ =>
    obtain ⟨q₁, hq₁, hq₁0⟩ := h₁
    obtain ⟨q₂, hq₂, hq₂0⟩ := h₂
    refine ⟨q₁ + q₂, fun ε ↦ ?_, ?_⟩
    · rw [map_add, hq₁, hq₂, map_add, Polynomial.eval_add]; ring
    · rw [Polynomial.eval_add, hq₁0, hq₂0, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [map_add, map_add]; ring
  | mul_X p i ih =>
    obtain ⟨q, hq, hq0⟩ := ih
    refine ⟨q * Polynomial.C (w i) + Polynomial.C (eval w p * d i) +
      Polynomial.X * q * Polynomial.C (d i), fun ε ↦ ?_, ?_⟩
    · rw [map_mul, hq, eval_X, map_mul, eval_X]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        zero_mul, add_zero, hq0, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
        eval_X]
      rw [Finset.sum_mul]
      have hsingle : ∑ v, d v * (eval w p * eval w (Pi.single (M := fun _ ↦ MvPolynomial σ K) v 1 i)) =
          eval w p * d i := by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro v _ hv; simp [Ne.symm hv]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hsingle, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- The limit upper profile over layered initial data. -/
private theorem limitUpper4_layered_pl (x₀ x₁ x₂ x₃ : K) (z : Fin 5 → K) (k : Fin 5) (c : K) :
    limitUpper4 (w3PerturbInit x₀ x₁ x₂ x₃ (0 : Edge5 → K) 0) z k c =
      topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) c := by
  funext v
  unfold limitUpper4
  rcases weight_cases (Fin.insertNth k true v) with hw3 | hw4 | hw5
  · have hv_w := weight_insertNth_true_eq_succ_pl k v
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
    rcases hcases with h | h | h <;> simp [w3PerturbInit, topProfile, hv_w, h]
  · have hv3 : Cube.weight v = 3 := (weight_insertNth_true_eq_four_iff_pl k v).mp hw4
    have hmiss : missCoord (Fin.insertNth k true v) = k.succAbove (lagW3Idx v) := by
      conv_lhs => rw [(lagW3_lagW3Idx hv3).symm]
      exact missCoord_insertNth_true_lagW3_pl k (lagW3Idx v)
    simp [hw4, hmiss, topProfile, hv3]
  · have hvT : v = top4V := ((insertNth_eq_top5_iff k true v).mp hw5).2
    subst hvT
    simp [weight_insertNth_true_top4V_pl k, topProfile_top4V]

/-- **First-order blow-up at a layered zero of the top pair, in all 26 directions.** Let `P` be
multiaffine and let the slope `∂_top P` and the constant term of `P` in the top value vanish at the
layered point `W = (x₀, x₁, x₂, x₃)`. Let `σ` be a direction of the 26 initial data of the
five-cube and `σ⁽ʲ⁾ = lower4 σ j` its restriction to lower face `j`. If the first-order slopes
`∇(∂_top P)(W) · σ⁽ʲ⁾` are nonzero, the limit values
`z j = −(∇P(W) · σ⁽ʲ⁾)/(∇(∂_top P)(W) · σ⁽ʲ⁾)` of the lower solves along the path
`layered + ε σ` satisfy the cross identity of the upper faces `i`, `i₀` for `topA`, `topB` at
`(x₁, x₂, x₃)`. (Gradients are taken at top value `0`.) -/
theorem layeredZero_firstOrder_pair_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (i i₀ : Fin 5) (hcross : crossPoly4 (polyFn P) i i₀ = 0) (σ : InitialData 4 K)
    (hσ : ∀ j : Fin 5, ∑ v, lower4 σ j v *
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (pderiv top4V P)) ≠ 0) :
    let z : Fin 5 → K := fun j ↦
      -(∑ v, lower4 σ j v * eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v P)) /
        (∑ v, lower4 σ j v *
          eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (pderiv top4V P)))
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i₀.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (i₀.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  classical
  intro z
  set W : Vertex 4 → K := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW
  set a₀ : InitialData 4 K := w3PerturbInit x₀ x₁ x₂ x₃ (0 : Edge5 → K) 0 with ha₀
  have hQ : MultiAffine4 (polyFn P) := multiAffine4_polyFn hMA
  -- lower faces of the layered data
  have hprof (j : Fin 5) (v : Vertex 4) : lower4 a₀ j v = W v := by
    by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
        revert j; decide
      simp [lower4, ext0, hw4, hW, topProfile_top4V]
    · rw [ha₀, lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ 0 0 j hv, hW]
      simp
  let aP : InitialVertex 4 → Polynomial K := fun w ↦
    Polynomial.C (a₀ w) + Polynomial.C (σ w) * Polynomial.X
  have hlow (j : Fin 5) (ε : K) :
      lower4 (fun w ↦ (aP w).eval ε) j = fun v ↦ W v + ε * lower4 σ j v := by
    funext v
    rw [← hprof j v]
    simp only [lower4, ext0, aP]
    split_ifs
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      ring
    · ring
  have hslope (x : Vertex 4 → K) : slope4 (polyFn P) x = eval x (pderiv top4V P) := by
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) x 1
    unfold slope4 polyFn
    linear_combination h1
  choose qA hqA hqA0 using fun j : Fin 5 ↦ exists_lineDeriv_pl (pderiv top4V P) W (lower4 σ j)
  choose qB hqB hqB0 using fun j : Fin 5 ↦ exists_lineDeriv_pl P W (lower4 σ j)
  have hA_ev (j : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (lowerA4 (polyFn P) j) = ε ^ 1 * (qA j).eval ε := by
    rw [eval_lowerA4 hQ, hslope, hlow, hqA, hA0, zero_add, pow_one]
  have hB_ev (j : Fin 5) (ε : K) :
      eval (fun w ↦ (aP w).eval ε) (lowerB4 (polyFn P) j) = ε ^ 1 * (qB j).eval ε := by
    rw [eval_lowerB4 hQ, hlow]
    change eval (fun v ↦ W v + ε * lower4 σ j v) P = _
    rw [hqB, hB0, zero_add, pow_one]
  have hα (j : Fin 5) : (qA j).eval 0 ≠ 0 := by rw [hqA0]; exact hσ j
  have hlim := crossPoly4_path_limit_pair hQ i i₀ hcross aP (fun _ ↦ 1) qA qB hA_ev hB_ev hα
  have ha₀' : (fun w ↦ (aP w).eval 0) = a₀ := by
    funext w
    simp [aP]
  have hz' : (fun j ↦ -(qB j).eval 0 / (qA j).eval 0) = z := by
    funext j
    rw [hqA0, hqB0]
  rw [ha₀', hz'] at hlim
  simp only [ha₀, limitUpper4_layered_pl] at hlim
  have hev (k : Fin 5) (c : K) :
      polyFn P (topProfile x₁ x₂ x₃ (fun m ↦ z (k.succAbove m)) c) =
        c * eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) +
          eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) :=
    eval_topProfile_eq hMA x₁ x₂ x₃ _ c
  rw [hev, hev, hev, hev] at hlim
  linear_combination hlim

end FirstOrder

section Weight2

variable {K : Type*} [Field K]

private theorem lower4_add_pl (σ₁ σ₂ : InitialData 4 K) (j : Fin 5) (v : Vertex 4) :
    lower4 (fun w ↦ σ₁ w + σ₂ w) j v = lower4 σ₁ j v + lower4 σ₂ j v := by
  simp only [lower4, ext0]
  split_ifs <;> simp

private theorem weight_insertNth_false_pl : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i false v : Vertex 5) = Cube.weight v := by
  decide

private theorem vertex4_cases_pl : ∀ v : Vertex 4,
    v = bot4V ∨ (∃ n : Fin 4, v = lagW3 n) ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ v = top4V := by
  decide

private theorem sum_topProfile_bot_w3_pl (s₀ : K) (y : Fin 4 → K) (D : Vertex 4 → K) :
    ∑ v, topProfile s₀ 0 0 y 0 v * D v = s₀ * D bot4V + ∑ n, y n * D (lagW3 n) := by
  classical
  have hinj : Function.Injective lagW3 := by decide
  have hbot : bot4V ∉ (Finset.univ.image lagW3 : Finset (Vertex 4)) := by decide
  rw [← Finset.sum_subset (Finset.subset_univ (insert bot4V (Finset.univ.image lagW3)))]
  · rw [Finset.sum_insert hbot, Finset.sum_image (fun n₁ _ n₂ _ h ↦ hinj h)]
    congr 1
  · intro v _ hv
    rw [Finset.mem_insert, Finset.mem_image, not_or] at hv
    rcases vertex4_cases_pl v with h | ⟨n, h⟩ | h | h | h
    · exact absurd h hv.1
    · exact absurd ⟨n, Finset.mem_univ n, h.symm⟩ hv.2
    · simp [topProfile, h]
    · simp [topProfile, h]
    · subst h; simp [topProfile_top4V]

/-- The first-order form of a direction with bottom entry `s₀` and weight-3 entries `u`. -/
private theorem sum_lower4_w3Perturb_pl (s₀ : K) (u : Edge5 → K) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (w3PerturbInit s₀ 0 0 0 u 1) j v * D v =
      s₀ * D bot4V + ∑ n, u (edge5Of j n) * D (lagW3 n) := by
  have h (v : Vertex 4) : lower4 (w3PerturbInit s₀ 0 0 0 u 1) j v =
      topProfile s₀ 0 0 (fun n ↦ u (edge5Of j n)) 0 v := by
    by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by
        revert j; decide
      simp [lower4, ext0, hw4, topProfile_top4V]
    · rw [lower4_w3PerturbInit_of_ne_top s₀ 0 0 0 u 1 j hv]
      simp
  simp only [h]
  exact sum_topProfile_bot_w3_pl s₀ _ D

/-- A nonzero polynomial over an infinite field has a non-root. -/
private theorem exists_eval_ne_zero_pl [Infinite K] {q : Polynomial K} (hq : q ≠ 0) :
    ∃ t : K, q.eval t ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hq (Polynomial.funext fun t ↦ by rw [hall t, Polynomial.eval_zero])

/-- If a vector `G` on the vertices of the four-cube is nonzero at a weight-2 vertex, some
direction `σ₂` of the initial data has `G · σ₂⁽ʲ⁾ ≠ 0` on all five lower faces. -/
private theorem exists_dir_forms_ne_zero_pl [Infinite K] (G : Vertex 4 → K) {v₂ : Vertex 4}
    (hw : Cube.weight v₂ = 2) (hG : G v₂ ≠ 0) :
    ∃ σ₂ : InitialData 4 K, ∀ j : Fin 5, ∑ v, lower4 σ₂ j v * G v ≠ 0 := by
  classical
  have hwt (i : Fin 5) : Cube.weight (Fin.insertNth i false v₂ : Vertex 5) < 4 := by
    rw [weight_insertNth_false_pl i v₂, hw]; decide
  let e : Fin 5 → InitialData 4 K := fun i w ↦
    if w = (⟨Fin.insertNth i false v₂, hwt i⟩ : InitialVertex 4) then 1 else 0
  let Λ : Fin 5 → Fin 5 → K := fun j i ↦ ∑ v, lower4 (e i) j v * G v
  have hΛjj (j : Fin 5) : Λ j j = G v₂ := by
    simp only [Λ]
    rw [Finset.sum_eq_single v₂]
    · have h1 : lower4 (e j) j v₂ = 1 := by simp [lower4, ext0, e, hwt j]
      rw [h1, one_mul]
    · intro v _ hv
      have h0 : lower4 (e j) j v = 0 := by
        simp only [lower4, ext0, e]
        split_ifs with h1 h2
        · exact absurd (Fin.insertNth_right_injective (α := fun _ : Fin 5 ↦ Bool) (p := j) false
            (congrArg Subtype.val h2)) hv
        · rfl
        · rfl
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let p : Fin 5 → Polynomial K := fun j ↦
    ∑ i : Fin 5, Polynomial.C (Λ j i) * Polynomial.X ^ (i : ℕ)
  have hp (j : Fin 5) : p j ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : Polynomial K ↦ q.coeff (j : ℕ)) h0
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single j] at hc
    · simp only [↓reduceIte, hΛjj] at hc
      exact hG hc
    · intro i _ hi
      rw [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hi
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨t, ht⟩ := exists_eval_ne_zero_pl (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hp j)
  rw [Polynomial.eval_prod] at ht
  refine ⟨fun w ↦ ∑ i : Fin 5, t ^ (i : ℕ) * e i w, fun j ↦ ?_⟩
  have hj := Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ j)
  have hlin : ∑ v, lower4 (fun w ↦ ∑ i : Fin 5, t ^ (i : ℕ) * e i w) j v * G v = (p j).eval t := by
    have hl (v : Vertex 4) : lower4 (fun w ↦ ∑ i : Fin 5, t ^ (i : ℕ) * e i w) j v =
        ∑ i : Fin 5, t ^ (i : ℕ) * lower4 (e i) j v := by
      simp only [lower4, ext0]
      split_ifs <;> simp
    simp only [hl, p, Λ, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hlin]
  exact hj

private theorem sum_lower4_w3Perturb_comm_pl (s₀ : K) (u : Edge5 → K) (j : Fin 5)
    (D : Vertex 4 → K) :
    ∑ v, lower4 (w3PerturbInit s₀ 0 0 0 u 1) j v * D v =
      D bot4V * s₀ + ∑ n, D (lagW3 n) * u (edge5Of j n) := by
  rw [sum_lower4_w3Perturb_pl, mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _

private theorem field_aux5_pl (α₃ β₃ Γ ζ : K) (hα : α₃ ≠ 0) (hΓ : Γ ≠ 0)
    (hL : α₃ * ζ + β₃ ≠ 0) :
    -((β₃ * (-Γ / (α₃ * ζ + β₃)) + Γ) / α₃) / (-Γ / (α₃ * ζ + β₃)) = ζ := by
  field_simp
  ring

/-- The gradient of the top slope `∂_top P` at the layered point `(x₀, x₁, x₂, x₃)`. -/
def layeredGradA (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) : K :=
  eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v (pderiv top4V P))

/-- The gradient of the constant term `P|_{top = 0}` at the layered point `(x₀, x₁, x₂, x₃)`. -/
def layeredGradB (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) : K :=
  eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv v P)

/-- **Weight-2 blow-up at a layered zero of the top pair.** Let `P` be multiaffine with vanishing
cross polynomials, and let the top slope and the constant term of `P` vanish at the layered point
`W = (x₀, x₁, x₂, x₃)`. Write `DA = ∇(∂_top P)(W)`, `DB = ∇(P|_{top = 0})(W)`, `α₃ = DA bot`,
`β₃ = DB bot`. Suppose `α₃ ≠ 0`; the weight-3 parts satisfy `α₃ DB = β₃ DA` (this is
`poleGradE = 0`); the weight-3 part of `DA` is nonzero with zero sum; and `α₃ DB − β₃ DA` is
nonzero at some weight-2 vertex (the weight-2 part of the gradient of `P` at `(W, top = −β₃/α₃)`
is nonzero). Then the top solve on the profile `(x₁, x₂, x₃)` does not depend on any weight-3
slot. -/
theorem topSlotPropAt_of_layeredZero_of_weight2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hE : ∀ n : Fin 4, layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) =
      layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n))
    (hsum : ∑ n : Fin 4, layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = 0)
    (ha : ∃ n : Fin 4, layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) ≠ 0)
    (hg : ∃ v₂ : Vertex 4, Cube.weight v₂ = 2 ∧
      layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v₂ -
        layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (m : Fin 4) : TopSlotPropAt P x₁ x₂ x₃ m := by
  classical
  unfold layeredGradA at hα hE hsum ha hg
  unfold layeredGradB at hE hg
  set W : Vertex 4 → K := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW
  set α₃ : K := eval W (pderiv bot4V (pderiv top4V P)) with hα₃
  set β₃ : K := eval W (pderiv bot4V P) with hβ₃
  set A := topA P x₁ x₂ x₃ with hA_def
  set B := topB P x₁ x₂ x₃ with hB_def
  have hAm : A.degreeOf m ≤ 1 := isMultiAffine_topA hMA x₁ x₂ x₃ m
  have hBm : B.degreeOf m ≤ 1 := isMultiAffine_topB hMA x₁ x₂ x₃ m
  obtain ⟨v₂, hw₂, hg₂⟩ := hg
  obtain ⟨σ₂, hσ₂⟩ := exists_dir_forms_ne_zero_pl
    (fun v ↦ α₃ * eval W (pderiv v P) - β₃ * eval W (pderiv v (pderiv top4V P))) hw₂ hg₂
  have hΓ (j : Fin 5) : α₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v P)) -
      β₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P))) ≠ 0 := by
    have h : ∑ v, lower4 σ₂ j v *
        (α₃ * eval W (pderiv v P) - β₃ * eval W (pderiv v (pderiv top4V P))) ≠ 0 := hσ₂ j
    have heq : ∑ v, lower4 σ₂ j v *
        (α₃ * eval W (pderiv v P) - β₃ * eval W (pderiv v (pderiv top4V P))) =
        α₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v P)) -
          β₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ by ring
    rwa [heq] at h
  -- the bad locus in the space of weight-3 values
  let g : MvPolynomial (Fin 4) K := ∏ k : Fin 4, (C α₃ * X k + C β₃)
  have hgev (y : Fin 4 → K) : eval y g = ∏ k, (α₃ * y k + β₃) := by simp [g]
  have hg : g ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ : Fin 4 ↦ (1 - β₃) / α₃)) h0
    rw [hgev, map_zero] at hev
    have h1 : α₃ * ((1 - β₃) / α₃) + β₃ = 1 := by
      rw [mul_div_cancel₀ _ hα]; ring
    simp [h1] at hev
  have hΩ : slotWronskian_pl m A B = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hg fun y hy ↦ ?_
    rw [hgev] at hy
    have hL : ∀ k, α₃ * y k + β₃ ≠ 0 := fun k ↦
      Finset.prod_ne_zero_iff.mp hy k (Finset.mem_univ k)
    obtain ⟨c₁, hc₁⟩ := Infinite.exists_notMem_finset ({-β₃ / α₃} : Finset K)
    obtain ⟨c₂, hc₂⟩ := Infinite.exists_notMem_finset ({-β₃ / α₃, c₁} : Finset K)
    simp only [Finset.mem_singleton] at hc₁
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₂
    have hadm (c : K) (hc : ¬ c = -β₃ / α₃) : α₃ * c + β₃ ≠ 0 := fun h0 ↦
      hc (eq_div_of_mul_eq hα (by linear_combination h0))
    -- the target limit values
    let ζ : Fin 5 → K := Fin.insertNth m.succ c₁ (update y m c₂)
    have hζsucc : ζ m.succ = c₁ := Fin.insertNth_apply_same _ _ _
    have hζabove (k : Fin 4) : ζ (m.succ.succAbove k) = update y m c₂ k :=
      Fin.insertNth_apply_succAbove _ _ _ _
    have hζcast : ζ m.castSucc = c₂ := by
      rw [← Fin.succAbove_succ_self m, hζabove, update_self]
    have hζother (m' : Fin 4) (hm' : m' ≠ m) : ζ (m.succ.succAbove m') = y m' := by
      rw [hζabove, update_of_ne hm']
    have hζadm (j : Fin 5) : α₃ * ζ j + β₃ ≠ 0 := by
      rcases face_cases_pl m j with rfl | rfl | ⟨m', hm', rfl⟩
      · rw [hζcast]; exact hadm c₂ hc₂.1
      · rw [hζsucc]; exact hadm c₁ hc₁
      · rw [hζother m' hm']; exact hL m'
    -- the prescribed first-order slopes, and a direction that realizes them
    obtain ⟨s₀, u, hsu⟩ := exists_bot_w3_faceForms_eq
      (fun n ↦ eval W (pderiv (lagW3 n) (pderiv top4V P)))
      (by rw [Fin.sum_univ_four] at hsum; exact hsum) ha hα
      (fun j ↦ -(α₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v P)) -
          β₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P)))) / (α₃ * ζ j + β₃) -
        ∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P)))
    have hEs (j : Fin 5) : α₃ * ∑ n, eval W (pderiv (lagW3 n) P) * u (edge5Of j n) =
        β₃ * ∑ n, eval W (pderiv (lagW3 n) (pderiv top4V P)) * u (edge5Of j n) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [← mul_assoc, hE n, mul_assoc]
    have hDA (j : Fin 5) :
        ∑ v, lower4 (fun w ↦ σ₂ w + w3PerturbInit s₀ 0 0 0 u 1 w) j v *
          eval W (pderiv v (pderiv top4V P)) =
        -(α₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v P)) -
          β₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P)))) / (α₃ * ζ j + β₃) := by
      have h1 := sum_lower4_w3Perturb_comm_pl s₀ u j
        (fun v ↦ eval W (pderiv v (pderiv top4V P)))
      beta_reduce at h1
      simp only [lower4_add_pl, add_mul, Finset.sum_add_distrib]
      rw [h1]
      linear_combination hsu j
    have hDB (j : Fin 5) :
        ∑ v, lower4 (fun w ↦ σ₂ w + w3PerturbInit s₀ 0 0 0 u 1 w) j v * eval W (pderiv v P) =
        (β₃ * (-(α₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v P)) -
          β₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P)))) / (α₃ * ζ j + β₃)) +
          (α₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v P)) -
            β₃ * (∑ v, lower4 σ₂ j v * eval W (pderiv v (pderiv top4V P))))) / α₃ := by
      have h1 := sum_lower4_w3Perturb_comm_pl s₀ u j (fun v ↦ eval W (pderiv v P))
      beta_reduce at h1
      rw [eq_div_iff hα]
      simp only [lower4_add_pl, add_mul, Finset.sum_add_distrib]
      rw [h1]
      linear_combination β₃ * hsu j + hEs j
    have hlim := layeredZero_firstOrder_pair_cross hMA x₀ x₁ x₂ x₃ hA0 hB0 m.castSucc m.succ
      (hcross _ _) (fun w ↦ σ₂ w + w3PerturbInit s₀ 0 0 0 u 1 w) (fun j ↦ by
        rw [hDA]
        exact div_ne_zero (neg_ne_zero.mpr (hΓ j)) (hζadm j))
    dsimp only at hlim
    simp only [← hW] at hlim
    have hz (j : Fin 5) :
        -(∑ v, lower4 (fun w ↦ σ₂ w + w3PerturbInit s₀ 0 0 0 u 1 w) j v * eval W (pderiv v P)) /
          (∑ v, lower4 (fun w ↦ σ₂ w + w3PerturbInit s₀ 0 0 0 u 1 w) j v *
            eval W (pderiv v (pderiv top4V P))) = ζ j := by
      rw [hDA, hDB]
      exact field_aux5_pl _ _ _ _ hα (hΓ j) (hζadm j)
    simp only [hz] at hlim
    have hpt1 : (fun m' ↦ ζ (m.castSucc.succAbove m')) = update y m c₁ := by
      funext m'
      by_cases hm' : m' = m
      · subst hm'; rw [update_self, Fin.succAbove_castSucc_self, hζsucc]
      · rw [update_of_ne hm', castSucc_succAbove_of_ne_pl m m' hm', hζother m' hm']
    have hpt2 : (fun m' ↦ ζ (m.succ.succAbove m')) = update y m c₂ := by
      funext m'; exact hζabove m'
    rw [hpt1, hpt2] at hlim
    have hWr := slot_cross_pl hAm hBm y c₁ c₂
    rw [sub_eq_zero.mpr hlim] at hWr
    exact (mul_eq_zero.mp hWr.symm).resolve_left (sub_ne_zero.mpr fun h ↦ hc₂.2 h.symm)
  intro y c
  have hWr := slot_cross_pl hAm hBm y c (y m)
  rw [hΩ, map_zero, mul_zero, update_eq_self] at hWr
  exact sub_eq_zero.mp hWr

/-! ### Identification of the layered gradients and the fifth split -/

omit [Field K] in
private theorem topProfile_update_w3_pl (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) (n : Fin 4)
    (c : K) :
    topProfile x₀ x₁ x₂ (update y n c) z = update (topProfile x₀ x₁ x₂ y z) (lagW3 n) c := by
  funext v
  by_cases hv : v = lagW3 n
  · subst hv
    have hw : Cube.weight (lagW3 n) = 3 := by revert n; decide
    simp [topProfile, hw, lagW3Idx_lagW3]
  · rw [update_of_ne hv]
    unfold topProfile
    by_cases hw : Cube.weight v = 3
    · have hne : lagW3Idx v ≠ n := fun h ↦ hv (by rw [← h, lagW3_lagW3Idx hw])
      simp [hw, update_of_ne hne]
    · simp [hw]

omit [Field K] in
private theorem topProfile_update_bot_pl (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z c : K) :
    topProfile c x₁ x₂ y z = update (topProfile x₀ x₁ x₂ y z) bot4V c := by
  funext v
  by_cases hv : v = bot4V
  · subst hv
    simp [topProfile, show Cube.weight bot4V = 0 by decide]
  · rw [update_of_ne hv]
    have hw : Cube.weight v ≠ 0 := by
      revert v; decide
    simp [topProfile, hw]

/-- The weight-3 entries of `layeredGradA` are the order-1 diagonal derivatives of `topA`. -/
theorem layeredGradA_lagW3 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ x₃ : K) (n : Fin 4) :
    layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) = diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) n := by
  classical
  have hdeg : (pderiv top4V P).degreeOf (lagW3 n) ≤ 1 :=
    (degreeOf_pderiv_le' top4V (lagW3 n) P).trans (hMA (lagW3 n))
  have h1 := eval_update_of_degreeOf_le_one hdeg (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) 1
  unfold diagTaylor1Vec layeredGradA
  rw [eval_pderiv_of_multiaffine (isMultiAffine_topA hMA x₀ x₁ x₂) n, eval_topA, eval_topA,
    topProfile_update_w3_pl, topProfile_update_w3_pl]
  linear_combination -h1

/-- The weight-3 entries of `layeredGradB` are the order-1 diagonal derivatives of `topB`. -/
theorem layeredGradB_lagW3 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ x₃ : K) (n : Fin 4) :
    layeredGradB P x₀ x₁ x₂ x₃ (lagW3 n) = diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) n := by
  classical
  have h1 := eval_update_of_degreeOf_le_one (hMA (lagW3 n)) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) 1
  unfold diagTaylor1Vec layeredGradB
  rw [eval_pderiv_of_multiaffine (isMultiAffine_topB hMA x₀ x₁ x₂) n, eval_topB, eval_topB,
    topProfile_update_w3_pl, topProfile_update_w3_pl]
  linear_combination -h1

/-- At a diagonal zero of `topA P x₀ x₁ x₂`, the bottom entry of `layeredGradA` is the diagonal
value of `topA P (x₀ + 1) x₁ x₂`. -/
theorem layeredGradA_bot {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ x₃ : K} (hA0 : eval (fun _ ↦ x₃) (topA P x₀ x₁ x₂) = 0) :
    layeredGradA P x₀ x₁ x₂ x₃ bot4V = eval (fun _ ↦ x₃) (topA P (x₀ + 1) x₁ x₂) := by
  classical
  have hdeg : (pderiv top4V P).degreeOf bot4V ≤ 1 :=
    (degreeOf_pderiv_le' top4V bot4V P).trans (hMA bot4V)
  have h1 := eval_update_of_degreeOf_le_one hdeg (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (x₀ + 1)
  have h0 := eval_update_of_degreeOf_le_one hdeg (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) x₀
  rw [← topProfile_update_bot_pl] at h1 h0
  rw [eval_topA] at hA0 ⊢
  unfold layeredGradA
  linear_combination h0 - h1 - hA0

/-- At a diagonal zero of `topB P x₀ x₁ x₂`, the bottom entry of `layeredGradB` is the diagonal
value of `topB P (x₀ + 1) x₁ x₂`. -/
theorem layeredGradB_bot {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ x₃ : K} (hB0 : eval (fun _ ↦ x₃) (topB P x₀ x₁ x₂) = 0) :
    layeredGradB P x₀ x₁ x₂ x₃ bot4V = eval (fun _ ↦ x₃) (topB P (x₀ + 1) x₁ x₂) := by
  classical
  have h1 := eval_update_of_degreeOf_le_one (hMA bot4V) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
    (x₀ + 1)
  have h0 := eval_update_of_degreeOf_le_one (hMA bot4V) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) x₀
  rw [← topProfile_update_bot_pl] at h1 h0
  rw [eval_topB] at hB0 ⊢
  unfold layeredGradB
  linear_combination h0 - h1 - hB0

/-- The layered substitution `X_v ↦ x_{|v|}` (`|v| ≤ 3`), top value `0`. -/
private def layeredSubst_pl (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  if h : Cube.weight v < 4 then X ⟨Cube.weight v, h⟩ else 0

private theorem eval_layeredSubst_pl (G : MvPolynomial (Vertex 4) K) (y₀ y₁ y₂ y₃ : K) :
    eval ![y₀, y₁, y₂, y₃] (aeval layeredSubst_pl G) =
      eval (topProfile y₀ y₁ y₂ (fun _ ↦ y₃) 0) G := by
  rw [eval_aeval_eq]
  refine congrArg (fun f ↦ eval f G) (funext fun v ↦ ?_)
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h <;> simp [layeredSubst_pl, topProfile, h]

/-- **Fifth split (pointwise form).** Let `P` be multiaffine with vanishing cross polynomials,
`Δ = 0` and `W₀(REV P) = 0`. Either the top solve on every profile `(p, q, r)` does not depend on
any weight-3 slot, or at every generic pole triple `(x₀, x₁, x₂)` and every `x₃` the product
`α₃ · a_n · (α₃ DB v₂ − β₃ DA v₂)` vanishes for all `n` and all weight-2 vertices `v₂`: where
`α₃ ≠ 0`, the weight-3 part `a` of `∇(∂_top P)` vanishes at the layered point, or the weight-2
part of the gradient of `P` at `(ψ, x₁, x₂, x₃, φ)` vanishes. -/
theorem topSlotPropAt_all_or_weight2_degenerate [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hΔ : allDegDisc P = 0) (hW0R : wronskian0 (complementPoly P) = 0) :
    (∀ (p q r : K) (m : Fin 4), TopSlotPropAt P p q r m) ∨
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ (n : Fin 4) (v₂ : Vertex 4),
        Cube.weight v₂ = 2 →
          layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) *
            (layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v₂ -
              layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v₂) = 0 := by
  classical
  by_cases hall : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple P x₀ x₁ x₂ → ∀ (n : Fin 4)
      (v₂ : Vertex 4), Cube.weight v₂ = 2 →
        layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ (lagW3 n) *
          (layeredGradA P x₀ x₁ x₂ x₃ bot4V * layeredGradB P x₀ x₁ x₂ x₃ v₂ -
            layeredGradB P x₀ x₁ x₂ x₃ bot4V * layeredGradA P x₀ x₁ x₂ x₃ v₂) = 0
  · exact Or.inr hall
  refine Or.inl ?_
  push Not at hall
  obtain ⟨x₀, x₁, x₂, x₃, hgen, n, v₂, hw₂, hne⟩ := hall
  let LA : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    aeval layeredSubst_pl (pderiv v (pderiv top4V P))
  let LB : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦ aeval layeredSubst_pl (pderiv v P)
  let M : MvPolynomial (Fin 4) K :=
    LA bot4V * LA (lagW3 n) * (LA bot4V * LB v₂ - LB bot4V * LA v₂)
  have hMev (y₀ y₁ y₂ y₃ : K) : eval ![y₀, y₁, y₂, y₃] M =
      layeredGradA P y₀ y₁ y₂ y₃ bot4V * layeredGradA P y₀ y₁ y₂ y₃ (lagW3 n) *
        (layeredGradA P y₀ y₁ y₂ y₃ bot4V * layeredGradB P y₀ y₁ y₂ y₃ v₂ -
          layeredGradB P y₀ y₁ y₂ y₃ bot4V * layeredGradA P y₀ y₁ y₂ y₃ v₂) := by
    simp only [M, LA, LB, map_mul, map_sub, eval_layeredSubst_pl]
    rfl
  intro p q r m
  refine topSlotPropAt_all_of_genericPole m M (fun y₀ y₁ y₂ y₃ hg hM ↦ ?_) hgen
    (x₃ := x₃) (by rw [hMev]; exact hne) p q r
  rw [hMev] at hM
  have hα := left_ne_zero_of_mul (left_ne_zero_of_mul hM)
  have han := right_ne_zero_of_mul (left_ne_zero_of_mul hM)
  have hg₂ := right_ne_zero_of_mul hM
  have hpole := poleTriple_of_genericPoleTriple hMA hΔ hW0R hg
  have hA0 := hpole.1 y₃
  have hB0 := hpole.2 y₃
  have hE0 (k : Fin 4) := poleGradE_eq_zero_of_genericPoleTriple hMA hcross hΔ hW0R hg y₃ k
  refine topSlotPropAt_of_layeredZero_of_weight2 hMA hcross y₀ y₁ y₂ y₃
    (by rw [← eval_topA]; exact hA0) (by rw [← eval_topB]; exact hB0) hα (fun k ↦ ?_) ?_
    ⟨n, han⟩ ⟨v₂, hw₂, hg₂⟩ m
  · have h := hE0 k
    unfold poleGradE at h
    rw [layeredGradA_bot hMA hA0, layeredGradB_bot hMA hB0, layeredGradA_lagW3 hMA,
      layeredGradB_lagW3 hMA]
    linear_combination h
  · have hs := diagTaylor1Vec_sum_eq_zero (isMultiAffine_topA hMA y₀ y₁ y₂) hpole.1 y₃
    rw [← hs]
    exact Finset.sum_congr rfl fun k _ ↦ layeredGradA_lagW3 hMA y₀ y₁ y₂ y₃ k

end Weight2

section Candidate

variable {K : Type*} [Field K]

theorem allDegDisc_complementPoly_eq_zero_pl {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- For an all-degree candidate `Q` with `Δ = 0` and `W₀(REV Q) = 0`, `poleGradE Q` vanishes at
every generic pole triple. -/
theorem poleGradE_eq_zero_of_allDegCandidate [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple Q x₀ x₁ x₂) (x₃ : K) (m : Fin 4) :
    poleGradE Q x₀ x₁ x₂ x₃ m = 0 :=
  poleGradE_eq_zero_of_genericPoleTriple hC.multiAffine
    (fun i j ↦ crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine)
      hC.consistent i j) hΔ hW0R hgen x₃ m

/-- The same for `REV Q`: for an all-degree candidate `Q` with `Δ = 0` and `W₀(Q) = 0`,
`poleGradE (REV Q)` vanishes at every generic pole triple of `REV Q`. In terms of `Q` this is the
weight-1 part of the gradient of `Q` at the layered points `(ψ, x₁, x₂, x₃, φ(x₂, x₃))`. -/
theorem poleGradE_complementPoly_eq_zero_of_allDegCandidate [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple (complementPoly Q) x₀ x₁ x₂) (x₃ : K) (m : Fin 4) :
    poleGradE (complementPoly Q) x₀ x₁ x₂ x₃ m = 0 :=
  poleGradE_eq_zero_of_allDegCandidate (allDegCandidate_complementPoly hC)
    (allDegDisc_complementPoly_eq_zero_pl hΔ)
    (by rw [complementPoly_involutive]; exact hW0) hgen x₃ m

end Candidate

section S2PoleGradLine

variable {K : Type*} [Field K]

/-- **The face-line residual of lane L7g's fourth split holds** (the stratum is empty in all of
World II; S2 is not used). -/
theorem hypWorldIIS2PoleGradLine [IsAlgClosed K] [CharZero K] : HypWorldIIS2PoleGradLine K := by
  intro Q hQ _ hΔ _ hW0R _ _ _ x₀ x₁ x₂ x₃ hgen hne _
  obtain ⟨m, hm⟩ := hne
  exact hm (poleGradE_eq_zero_of_allDegCandidate (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hW0R
    hgen x₃ m)

/-- **Conditional S2.** `HypWorldIIS2` follows from the zero-gradient residual alone. -/
theorem hypWorldIIS2_of_poleGradZero [IsAlgClosed K] [CharZero K]
    (hZ : HypWorldIIS2PoleGradZero K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_poleGrad_split hZ hypWorldIIS2PoleGradLine

/-- The zero-gradient residual is equivalent to `HypWorldIIS2`: its extra hypothesis is a theorem
(`poleGradE_eq_zero_of_genericPoleTriple`). -/
theorem hypWorldIIS2PoleGradZero_iff [IsAlgClosed K] [CharZero K] :
    HypWorldIIS2PoleGradZero K ↔ HypWorldIIS2 K :=
  ⟨hypWorldIIS2_of_poleGradZero,
    fun h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 _ ↦ h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1⟩

end S2PoleGradLine

end IntegrableSystems.BHCC.GlobalO1Branch2W2
