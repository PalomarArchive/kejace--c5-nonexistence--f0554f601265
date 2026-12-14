module

public import IntegrableSystems.BHCC.PacketLift4

/-!
# S2-B8: the pair-plus-linear family on the 5-cube, all branches

The pair-plus-linear residual `Q_{c₀,d}(f) = c₀ f₀ f₁₅ + ∑_m d_m f_m`
(`LinearAugmentedPair.residual`) has top slope `c₀ f₀ + d₁₅` and a solve that is linear in the
non-base entries of a face. `PacketLift4` decided `Consistent5` for `c₀ ≠ 0`, `d₁₅ = 0`. Here
`d₁₅ ≠ 0` is allowed.

* `lower4_vertex_zero_eq`, `upper4_vertex_zero_eq`: the base entries of the ten faces;
* `forwardRegular4_linearAugmented_iff`, `solve4_linearAugmented`: regularity and the solve;
* `consistent5_linearAugmented_pair`: the reducible member `(c₀ f₀ + d₁₅) f₁₅` is `Consistent5`;
* `top4_linearAugmented_perturb_three`, `top4_linearAugmented_perturb_low`: responses of the
  tops to a weight-three and to a low initial value;
* `linearAugmented_w3_eq_zero`, `linearAugmented_low_eq_zero`,
  `linearAugmented_base_mul_top_eq_zero`: necessity for `c₀ ≠ 0`;
* `consistent5_linearAugmented_full_iff`: `Consistent5` for `c₀ ≠ 0` iff every coefficient off
  the base and the top vanishes and `d₀ d₁₅ = 0`;
* `not_consistent5_linearAugmented_zero_zero`: `c₀ = d₁₅ = 0` is excluded;
* `consistent5_linearAugmented_rankOne`, `linearAugmented_linear_relation`,
  `consistent5_linearAugmented_linear_iff`: for `c₀ = 0`, `d₁₅ ≠ 0`, `Consistent5` iff the
  coefficients are rank one, `d_v = d₁₅ ∏_{v_k = false} (r_k / d₁₅)`.

Together these decide `Consistent5` on the whole B2 family over an infinite field.
Scope: the B2 family only; consistent members are reducible (`c₀ ≠ 0`) or linear (`c₀ = 0`).
This is not a BHCC nonexistence statement beyond B2.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Named vertices -/

/-- The all-false vertex of the 5-cube, as an initial vertex. -/
def lagBase : Cube.InitialVertex 4 := ⟨fun _ ↦ false, by decide⟩

/-- The singleton `{i}` of the 5-cube, as an initial vertex. -/
def lagSingle (i : Fin 5) : Cube.InitialVertex 4 :=
  ⟨Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 0), by revert i; decide⟩

/-- The weight-three vertex of the 4-cube missing coordinate `k`. -/
def lagW3 (k : Fin 4) : Cube.Vertex 4 := update top4V k false

/-- The weight-three vertex of the 5-cube that is false exactly at `k` and `k + 1`. -/
def lagPair (k : Fin 4) : Cube.InitialVertex 4 :=
  ⟨Fin.insertNth k.castSucc false (lagW3 k), by revert k; decide⟩

/-! ## Slopes, solves and regularity -/

/-- **Base entry of a lower face** (named form of `lower4_vertex_zero`): the all-false
vertex. -/
theorem lower4_vertex_zero_eq (a : Cube.InitialData 4 K) (j : Fin 5) :
    lower4 a j (OppositeVertex4.vertex 0) = a lagBase := by
  have h : (Fin.insertNth j false (OppositeVertex4.vertex (n := 4) 0) : Cube.Vertex 5) =
      fun _ ↦ false := by revert j; decide
  unfold lower4 ext0
  rw [h]
  exact dif_pos lagBase.2

/-- **Base entry of an upper face** (named form of `upper4_vertex_zero`): the singleton. -/
theorem upper4_vertex_zero_eq (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (i : Fin 5) : upper4 Q a i (OppositeVertex4.vertex 0) = a (lagSingle i) := by
  unfold upper4 ext1
  exact dif_pos (lagSingle i).2

/-- **Regularity of the pair-plus-linear family**: forward regularity depends only on the base
and the five singletons. -/
theorem forwardRegular4_linearAugmented_iff (c₀ : K) (d : Cube.Vertex 4 → K)
    (a : Cube.InitialData 4 K) :
    ForwardRegular4 (LinearAugmentedPair.residual c₀ d) a ↔
      c₀ * a lagBase + d (OppositeVertex4.vertex 15) ≠ 0 ∧
        ∀ i, c₀ * a (lagSingle i) + d (OppositeVertex4.vertex 15) ≠ 0 := by
  simp only [ForwardRegular4, slope4_linearAugmented, lower4_vertex_zero_eq,
    upper4_vertex_zero_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1 0, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun _ ↦ h1, h2⟩

/-- **The solve of the pair-plus-linear family**: minus the linear part off the top, over the
slope (unconditionally, with the field convention `x / 0 = 0`). -/
theorem solve4_linearAugmented (c₀ : K) (d : Cube.Vertex 4 → K) (f : Cube.Vertex 4 → K) :
    solve4 (LinearAugmentedPair.residual c₀ d) f =
      -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15), d m * f m) /
        (c₀ * f (OppositeVertex4.vertex 0) + d (OppositeVertex4.vertex 15)) := by
  rw [solve4, slope4_linearAugmented, top4V_eq_vertex,
    LinearAugmentedConsistency.residual_vertex15, mul_zero, zero_add]

/-- The change of the solve under a change of the non-base entries of a face. -/
private theorem solve4_linearAugmented_sub (c₀ : K) (d : Cube.Vertex 4 → K)
    {F F' : Cube.Vertex 4 → K}
    (h0 : F' (OppositeVertex4.vertex 0) = F (OppositeVertex4.vertex 0)) :
    solve4 (LinearAugmentedPair.residual c₀ d) F' - solve4 (LinearAugmentedPair.residual c₀ d) F =
      -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15), d m * (F' m - F m)) /
        (c₀ * F (OppositeVertex4.vertex 0) + d (OppositeVertex4.vertex 15)) := by
  rw [solve4_linearAugmented, solve4_linearAugmented, h0]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-! ## The reducible member with `d₁₅ ≠ 0` -/

/-- **Sufficiency, `d₁₅ ≠ 0`**: over an infinite field, if every linear coefficient other than
`d₁₅ ≠ 0` vanishes, `Q = (c₀ f₀ + d₁₅) f₁₅` is `Consistent5` (every solve is `0`). -/
theorem consistent5_linearAugmented_pair [Infinite K] (c₀ : K) (d : Cube.Vertex 4 → K)
    (ht : d (OppositeVertex4.vertex 15) ≠ 0)
    (h0 : ∀ m, m ≠ OppositeVertex4.vertex 15 → d m = 0) :
    Consistent5 (LinearAugmentedPair.residual c₀ d) := by
  have hQ := multiAffine4_linearAugmented c₀ d
  have hsolve : ∀ f, solve4 (LinearAugmentedPair.residual c₀ d) f = 0 := fun f ↦ by
    rw [solve4_linearAugmented, Finset.sum_eq_zero fun m hm ↦ by
      rw [h0 m (Finset.ne_of_mem_erase hm), zero_mul], neg_zero, zero_div]
  refine consistent5_of_genericAgree4 hQ ⟨regPoly4 _, fun h ↦ ?_, fun a ha ↦
    ⟨(eval_regPoly4_ne_zero_iff hQ a).mp ha, fun i ↦ by simp only [top4, hsolve]⟩⟩
  have h1 : eval (0 : Cube.InitialData 4 K) (regPoly4 (LinearAugmentedPair.residual c₀ d)) ≠ 0 :=
    (eval_regPoly4_ne_zero_iff hQ 0).mpr ((forwardRegular4_linearAugmented_iff c₀ d 0).mpr
      ⟨by simpa using ht, fun i ↦ by simpa using ht⟩)
  rw [h, map_zero] at h1
  exact h1 rfl

/-! ## Response to a weight-three initial value -/

set_option maxRecDepth 5000 in
/-- The weight-three vertex `lagPair k` lies in lower faces `k`, `k + 1` only, at local
position `lagW3 k` (finite check). -/
private theorem insertNth_false_eq_lagPair (k : Fin 4) (l : Fin 5) (m : Cube.Vertex 4) :
    Fin.insertNth l false m = (lagPair k).val ↔
      (l = k.castSucc ∨ l = k.succ) ∧ m = lagW3 k := by
  revert k l m; decide

set_option maxRecDepth 5000 in
/-- Upper face `k` reads the lower value `k + 1` only at local position `lagW3 k`; it never
reads lower value `k` (finite check). -/
private theorem upper_castSucc_reads (k : Fin 4) (m : Cube.Vertex 4) :
    (Cube.weight (Fin.insertNth k.castSucc true m) = 4 ∧
      (missCoord (Fin.insertNth k.castSucc true m) = k.castSucc ∨
        missCoord (Fin.insertNth k.castSucc true m) = k.succ)) ↔ m = lagW3 k := by
  revert k m; decide

set_option maxRecDepth 5000 in
/-- Upper face `k + 1` reads the lower value `k` only at local position `lagW3 k`; it never
reads lower value `k + 1` (finite check). -/
private theorem upper_succ_reads (k : Fin 4) (m : Cube.Vertex 4) :
    (Cube.weight (Fin.insertNth k.succ true m) = 4 ∧
      (missCoord (Fin.insertNth k.succ true m) = k.castSucc ∨
        missCoord (Fin.insertNth k.succ true m) = k.succ)) ↔ m = lagW3 k := by
  revert k m; decide

private theorem lagW3_ne_vertex15 (k : Fin 4) : lagW3 k ≠ OppositeVertex4.vertex (n := 4) 15 := by
  revert k; decide

private theorem lagBase_ne_lagPair (k : Fin 4) : lagBase ≠ lagPair k := by
  revert k; decide

private theorem lagSingle_ne_lagPair (k : Fin 4) (i : Fin 5) : lagSingle i ≠ lagPair k := by
  revert k i; decide

private theorem insertNth_true_ne_lagPair (k : Fin 4) (m : Cube.Vertex 4) :
    Fin.insertNth k.castSucc true m ≠ (lagPair k).val ∧
      Fin.insertNth k.succ true m ≠ (lagPair k).val := by
  revert k m; decide

/-- The entry change of a lower face under `a_W ↦ a_W + 1`. -/
private theorem lower4_update_sub (a : Cube.InitialData 4 K) (W : Cube.InitialVertex 4)
    (l : Fin 5) (m : Cube.Vertex 4) :
    lower4 (update a W (a W + 1)) l m - lower4 a l m =
      if Fin.insertNth l false m = W.val then 1 else 0 := by
  unfold lower4 ext0
  by_cases h1 : Cube.weight (Fin.insertNth l false m) < 4
  · rw [dif_pos h1, dif_pos h1]
    by_cases h2 : Fin.insertNth l false m = W.val
    · rw [if_pos h2, show (⟨_, h1⟩ : Cube.InitialVertex 4) = W from Subtype.ext h2,
        update_self]
      ring
    · rw [if_neg h2, update_of_ne (fun h ↦ h2 (congrArg Subtype.val h))]
      ring
  · rw [dif_neg h1, dif_neg h1, if_neg (fun (h : Fin.insertNth l false m = W.val) ↦ h1 (h ▸ W.2)),
    sub_zero]

/-- The lower values change by `-r_k / L` on faces `k`, `k + 1` and not elsewhere. -/
private theorem lowerVal4_update_sub (c₀ : K) (d : Cube.Vertex 4 → K)
    (a : Cube.InitialData 4 K) (k : Fin 4) (l : Fin 5) :
    lowerVal4 (LinearAugmentedPair.residual c₀ d) (update a (lagPair k) (a (lagPair k) + 1)) l -
        lowerVal4 (LinearAugmentedPair.residual c₀ d) a l =
      if l = k.castSucc ∨ l = k.succ then
        -d (lagW3 k) / (c₀ * a lagBase + d (OppositeVertex4.vertex 15)) else 0 := by
  unfold lowerVal4
  rw [solve4_linearAugmented_sub c₀ d (by
    rw [lower4_vertex_zero_eq, lower4_vertex_zero_eq, update_of_ne (lagBase_ne_lagPair k)]),
    lower4_vertex_zero_eq]
  simp only [lower4_update_sub, insertNth_false_eq_lagPair, mul_ite, mul_one, mul_zero]
  by_cases hl : l = k.castSucc ∨ l = k.succ
  · simp only [hl, true_and, ite_true]
    rw [Finset.sum_ite_eq' _ _ d]
    rw [if_pos (Finset.mem_erase.mpr ⟨lagW3_ne_vertex15 k, Finset.mem_univ _⟩)]
  · simp only [hl, false_and, ite_false, Finset.sum_const_zero, neg_zero, zero_div]

/-- The entry change of an upper face not containing `lagPair k`. -/
private theorem upper4_update_sub (c₀ : K) (d : Cube.Vertex 4 → K)
    (a : Cube.InitialData 4 K) (k : Fin 4) (u : Fin 5)
    (hu : ∀ m, Fin.insertNth u true m ≠ (lagPair k).val) (m : Cube.Vertex 4) :
    upper4 (LinearAugmentedPair.residual c₀ d) (update a (lagPair k) (a (lagPair k) + 1)) u m -
        upper4 (LinearAugmentedPair.residual c₀ d) a u m =
      if Cube.weight (Fin.insertNth u true m) = 4 ∧
          (missCoord (Fin.insertNth u true m) = k.castSucc ∨
            missCoord (Fin.insertNth u true m) = k.succ) then
        -d (lagW3 k) / (c₀ * a lagBase + d (OppositeVertex4.vertex 15)) else 0 := by
  unfold upper4 ext1
  by_cases h1 : Cube.weight (Fin.insertNth u true m) < 4
  · rw [dif_pos h1, dif_pos h1, update_of_ne (fun h ↦ hu m (congrArg Subtype.val h)),
      sub_self, if_neg (fun h ↦ by omega)]
  · rw [dif_neg h1, dif_neg h1]
    by_cases h2 : Cube.weight (Fin.insertNth u true m) = 4
    · rw [if_pos h2, if_pos h2, lowerVal4_update_sub, ite_and, if_pos h2]
    · rw [if_neg h2, if_neg h2, sub_self, if_neg (fun h ↦ h2 h.1)]

/-- **Response to a weight-three initial value**: raising `a` at the 5-cube vertex false
exactly at `k`, `k + 1` by `1` changes `top_k` by `r_k² / (L L_k)` and `top_{k+1}` by
`r_k² / (L L_{k+1})`, where `r_k = d(lagW3 k)`, `L = c₀ a_∅ + d₁₅`, `L_i = c₀ a_{i} + d₁₅`
(an identity, with the field convention `x / 0 = 0`). -/
theorem top4_linearAugmented_perturb_three (c₀ : K) (d : Cube.Vertex 4 → K)
    (a : Cube.InitialData 4 K) (k : Fin 4) :
    top4 (LinearAugmentedPair.residual c₀ d) (update a (lagPair k) (a (lagPair k) + 1))
          k.castSucc - top4 (LinearAugmentedPair.residual c₀ d) a k.castSucc =
        d (lagW3 k) ^ 2 / ((c₀ * a lagBase + d (OppositeVertex4.vertex 15)) *
          (c₀ * a (lagSingle k.castSucc) + d (OppositeVertex4.vertex 15))) ∧
      top4 (LinearAugmentedPair.residual c₀ d) (update a (lagPair k) (a (lagPair k) + 1))
          k.succ - top4 (LinearAugmentedPair.residual c₀ d) a k.succ =
        d (lagW3 k) ^ 2 / ((c₀ * a lagBase + d (OppositeVertex4.vertex 15)) *
          (c₀ * a (lagSingle k.succ) + d (OppositeVertex4.vertex 15))) := by
  have hmem : lagW3 k ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15) :=
    Finset.mem_erase.mpr ⟨lagW3_ne_vertex15 k, Finset.mem_univ _⟩
  constructor
  · unfold top4
    rw [solve4_linearAugmented_sub c₀ d (by
      rw [upper4_vertex_zero_eq, upper4_vertex_zero_eq, update_of_ne (lagSingle_ne_lagPair k _)]),
      upper4_vertex_zero_eq]
    simp only [upper4_update_sub c₀ d a k _ (fun m ↦ (insertNth_true_ne_lagPair k m).1),
      upper_castSucc_reads, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' _ _ (fun m ↦ d m * _), if_pos hmem, div_mul_eq_div_div]
    ring
  · unfold top4
    rw [solve4_linearAugmented_sub c₀ d (by
      rw [upper4_vertex_zero_eq, upper4_vertex_zero_eq, update_of_ne (lagSingle_ne_lagPair k _)]),
      upper4_vertex_zero_eq]
    simp only [upper4_update_sub c₀ d a k _ (fun m ↦ (insertNth_true_ne_lagPair k m).2),
      upper_succ_reads, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' _ _ (fun m ↦ d m * _), if_pos hmem, div_mul_eq_div_div]
    ring

/-- The perturbation of `lagPair k` keeps forward regularity (it is neither the base nor a
singleton). -/
theorem forwardRegular4_linearAugmented_update_lagPair (c₀ : K) (d : Cube.Vertex 4 → K)
    (a : Cube.InitialData 4 K) (k : Fin 4) (y : K) :
    ForwardRegular4 (LinearAugmentedPair.residual c₀ d) (update a (lagPair k) y) ↔
      ForwardRegular4 (LinearAugmentedPair.residual c₀ d) a := by
  simp only [forwardRegular4_linearAugmented_iff, update_of_ne (lagBase_ne_lagPair k),
    update_of_ne (lagSingle_ne_lagPair k _)]

/-! ## Response to a low initial value -/

/-- `insertNth 0 true S` is initial when `S` has weight at most two (finite check); used to
name the perturbed vertex of `top4_linearAugmented_perturb_low`. -/
theorem weight_insertNth_zero_true_lt (S : Cube.Vertex 4) (hS : Cube.weight S ≤ 2) :
    Cube.weight (Fin.insertNth 0 true S : Cube.Vertex 5) < 4 := by
  revert S; decide

/-- The 5-cube vertex `insertNth 0 true S` for `S` of weight at most two, as an initial
vertex. -/
def lagLow (S : Cube.Vertex 4) (hS : Cube.weight S ≤ 2) : Cube.InitialVertex 4 :=
  ⟨Fin.insertNth 0 true S, weight_insertNth_zero_true_lt S hS⟩

private theorem exists_lagW3_of_weight (u : Fin 5) (m : Cube.Vertex 4)
    (h : Cube.weight (Fin.insertNth u true m) = 4) : ∃ k, m = lagW3 k := by
  revert u m; decide

private theorem insertNth_zero_true_inj (m S : Cube.Vertex 4) :
    (Fin.insertNth 0 true m : Cube.Vertex 5) = Fin.insertNth 0 true S ↔ m = S := by
  revert m S; decide

private theorem lagSingle_ne_insertNth_zero (S : Cube.Vertex 4) (hS : 1 ≤ Cube.weight S)
    (i : Fin 5) : (lagSingle i).val ≠ Fin.insertNth 0 true S := by
  revert S i; decide

private theorem lagBase_ne_insertNth_zero (S : Cube.Vertex 4) :
    lagBase.val ≠ Fin.insertNth 0 true S := by
  revert S; decide

/-- Perturbing a vertex that is neither the base nor a singleton keeps forward regularity. -/
private theorem forwardRegular4_linearAugmented_update (c₀ : K) (d : Cube.Vertex 4 → K)
    (a : Cube.InitialData 4 K) (T : Cube.InitialVertex 4) (hb : lagBase ≠ T)
    (hs : ∀ i, lagSingle i ≠ T) (y : K) :
    ForwardRegular4 (LinearAugmentedPair.residual c₀ d) (update a T y) ↔
      ForwardRegular4 (LinearAugmentedPair.residual c₀ d) a := by
  simp only [forwardRegular4_linearAugmented_iff, update_of_ne hb, update_of_ne (hs _)]

/-- With all `r_k = 0`, a top responds only to the initial entries of its own upper face. -/
private theorem top4_update_sub_of_w3 (c₀ : K) (d : Cube.Vertex 4 → K)
    (hr : ∀ k, d (lagW3 k) = 0) (a : Cube.InitialData 4 K) (T : Cube.InitialVertex 4)
    (hT : ∀ i, lagSingle i ≠ T) (u : Fin 5) :
    top4 (LinearAugmentedPair.residual c₀ d) (update a T (a T + 1)) u -
        top4 (LinearAugmentedPair.residual c₀ d) a u =
      -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15),
          d m * if Fin.insertNth u true m = T.val then 1 else 0) /
        (c₀ * a (lagSingle u) + d (OppositeVertex4.vertex 15)) := by
  unfold top4
  rw [solve4_linearAugmented_sub c₀ d (by
    rw [upper4_vertex_zero_eq, upper4_vertex_zero_eq, update_of_ne (hT u)]),
    upper4_vertex_zero_eq]
  congr 2
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  unfold upper4 ext1
  by_cases h1 : Cube.weight (Fin.insertNth u true m) < 4
  · rw [dif_pos h1, dif_pos h1]
    by_cases h2 : Fin.insertNth u true m = T.val
    · rw [if_pos h2, show (⟨_, h1⟩ : Cube.InitialVertex 4) = T from Subtype.ext h2,
        update_self]
      ring
    · rw [if_neg h2, update_of_ne (fun h ↦ h2 (congrArg Subtype.val h))]
      ring
  · rw [dif_neg h1, dif_neg h1,
      if_neg (fun (h : Fin.insertNth u true m = T.val) ↦ h1 (h ▸ T.2))]
    by_cases h2 : Cube.weight (Fin.insertNth u true m) = 4
    · obtain ⟨k, rfl⟩ := exists_lagW3_of_weight u m h2
      rw [hr k]
      ring
    · rw [if_neg h2, if_neg h2]
      ring

/-- **Response to a low initial value**: if every `r_k = d(lagW3 k)` vanishes, raising `a` at
`insertNth 0 true S` (`1 ≤ wt S ≤ 2`) by `1` changes `top_0` by `-d_S / L_0` and leaves
`top_j` unchanged for every `j` with `(insertNth 0 true S)_j = false` (an identity, with the
field convention `x / 0 = 0`). -/
theorem top4_linearAugmented_perturb_low (c₀ : K) (d : Cube.Vertex 4 → K)
    (hr : ∀ k, d (lagW3 k) = 0) (a : Cube.InitialData 4 K) (S : Cube.Vertex 4)
    (hS1 : 1 ≤ Cube.weight S) (hS2 : Cube.weight S ≤ 2) {j : Fin 5}
    (hj : (Fin.insertNth 0 true S : Cube.Vertex 5) j = false) :
    top4 (LinearAugmentedPair.residual c₀ d) (update a (lagLow S hS2) (a (lagLow S hS2) + 1)) 0 -
        top4 (LinearAugmentedPair.residual c₀ d) a 0 =
      -d S / (c₀ * a (lagSingle 0) + d (OppositeVertex4.vertex 15)) ∧
    top4 (LinearAugmentedPair.residual c₀ d) (update a (lagLow S hS2) (a (lagLow S hS2) + 1)) j =
      top4 (LinearAugmentedPair.residual c₀ d) a j := by
  have hT : ∀ i, lagSingle i ≠ lagLow S hS2 := fun i h ↦
    lagSingle_ne_insertNth_zero S hS1 i (congrArg Subtype.val h)
  have hS15 : S ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15) := by
    refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
    rw [h] at hS2
    revert hS2
    decide
  constructor
  · rw [top4_update_sub_of_w3 c₀ d hr a _ hT]
    simp only [lagLow, insertNth_zero_true_inj, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' _ _ d, if_pos hS15]
  · rw [← sub_eq_zero, top4_update_sub_of_w3 c₀ d hr a _ hT,
      Finset.sum_eq_zero fun m _ ↦ ?_, neg_zero, zero_div]
    rw [if_neg, mul_zero]
    intro h
    have h' := congrFun h j
    rw [Fin.insertNth_apply_same] at h'
    simp only [lagLow] at h'
    rw [hj] at h'
    exact Bool.noConfusion h'

/-! ## Necessity for `c₀ ≠ 0` -/

/-- The test datum: base `α`, singletons alternating `α, β, α, β, α`, zero elsewhere. -/
private def lagDatum (α β : K) : Cube.InitialData 4 K := fun v ↦
  if Cube.weight v.val ≤ 1 then (if v.val 1 = true ∨ v.val 3 = true then β else α) else 0

private theorem lagDatum_base (α β : K) : lagDatum α β lagBase = α := by
  have hw : Cube.weight lagBase.val ≤ 1 := by decide
  have hc : ¬ (lagBase.val 1 = true ∨ lagBase.val 3 = true) := by decide
  simp only [lagDatum, if_pos hw, if_neg hc]

private theorem lagDatum_single (α β : K) (i : Fin 5) :
    lagDatum α β (lagSingle i) = if i = 1 ∨ i = 3 then β else α := by
  have hw : Cube.weight (lagSingle i).val ≤ 1 := by revert i; decide
  have hc : ((lagSingle i).val 1 = true ∨ (lagSingle i).val 3 = true) ↔ (i = 1 ∨ i = 3) := by
    revert i; decide
  simp only [lagDatum, if_pos hw]
  exact if_congr hc rfl rfl

private theorem castSucc_alt (k : Fin 4) :
    (k.castSucc = 1 ∨ k.castSucc = 3) ↔ ¬ (k.succ = (1 : Fin 5) ∨ k.succ = 3) := by
  revert k; decide

/-- A forward-regular datum whose adjacent singleton values differ. -/
private theorem exists_lag_datum [Infinite K] {c₀ : K} (hc₀ : c₀ ≠ 0) (d : Cube.Vertex 4 → K) :
    ∃ a : Cube.InitialData 4 K, ForwardRegular4 (LinearAugmentedPair.residual c₀ d) a ∧
      ∀ k : Fin 4, a (lagSingle k.castSucc) ≠ a (lagSingle k.succ) := by
  classical
  set t := d (OppositeVertex4.vertex (n := 4) 15)
  have key : ∀ x : K, x ≠ -t / c₀ → c₀ * x + t ≠ 0 := fun x hx h ↦
    hx ((eq_div_iff hc₀).mpr (by linear_combination h))
  obtain ⟨α, hα⟩ := Infinite.exists_notMem_finset ({-t / c₀} : Finset K)
  obtain ⟨β, hβ⟩ := Infinite.exists_notMem_finset ({-t / c₀, α} : Finset K)
  have hαβ : α ≠ β := fun h ↦ hβ (by simp [h])
  have hα' := key α (fun h ↦ hα (by simp [h]))
  have hβ' := key β (fun h ↦ hβ (by simp [h]))
  refine ⟨lagDatum α β, (forwardRegular4_linearAugmented_iff c₀ d _).mpr
    ⟨by rw [lagDatum_base]; exact hα', fun i ↦ ?_⟩, fun k ↦ ?_⟩
  · rw [lagDatum_single]
    split_ifs
    · exact hβ'
    · exact hα'
  · rw [lagDatum_single, lagDatum_single]
    by_cases hk : k.castSucc = 1 ∨ k.castSucc = 3
    · rw [if_pos hk, if_neg ((castSucc_alt k).mp hk)]
      exact Ne.symm hαβ
    · rw [if_neg hk, if_pos (not_not.mp (mt (castSucc_alt k).mpr hk))]
      exact hαβ

/-- **Necessity (a)**: over an infinite field, if `c₀ ≠ 0` and `Q_{c₀,d}` is `Consistent5`,
every weight-three coefficient `r_k = d(lagW3 k)` vanishes. -/
theorem linearAugmented_w3_eq_zero [Infinite K] {c₀ : K} (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) (hc : Consistent5 (LinearAugmentedPair.residual c₀ d)) (k : Fin 4) :
    d (lagW3 k) = 0 := by
  have hQ := multiAffine4_linearAugmented c₀ d
  obtain ⟨a, ha, hne⟩ := exists_lag_datum hc₀ d
  obtain ⟨hL, hLi⟩ := (forwardRegular4_linearAugmented_iff c₀ d a).mp ha
  have ha' := (forwardRegular4_linearAugmented_update_lagPair c₀ d a k
    (a (lagPair k) + 1)).mpr ha
  have hA := agree4_of_consistent5 hQ hc ha
  have hA' := agree4_of_consistent5 hQ hc ha'
  obtain ⟨h1, h2⟩ := top4_linearAugmented_perturb_three c₀ d a k
  rw [hA' k.castSucc, hA k.castSucc] at h1
  rw [hA' k.succ, hA k.succ, h1, div_eq_div_iff (mul_ne_zero hL (hLi _))
    (mul_ne_zero hL (hLi _))] at h2
  have h3 : d (lagW3 k) ^ 2 * ((c₀ * (c₀ * a lagBase + d (OppositeVertex4.vertex 15))) *
      (a (lagSingle k.succ) - a (lagSingle k.castSucc))) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h | h
  · exact pow_eq_zero_iff two_ne_zero |>.mp h
  · exact absurd h (mul_ne_zero (mul_ne_zero hc₀ hL) (sub_ne_zero.mpr (hne k).symm))

private theorem exists_false_insertNth_zero (S : Cube.Vertex 4) (hS : Cube.weight S ≤ 2) :
    ∃ j, (Fin.insertNth 0 true S : Cube.Vertex 5) j = false := by
  revert S; decide

/-- **Necessity (b)**: over an infinite field, if `c₀ ≠ 0` and `Q_{c₀,d}` is `Consistent5`,
every coefficient of weight one or two vanishes. -/
theorem linearAugmented_low_eq_zero [Infinite K] {c₀ : K} (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) (hc : Consistent5 (LinearAugmentedPair.residual c₀ d)) (S : Cube.Vertex 4)
    (hS1 : 1 ≤ Cube.weight S) (hS2 : Cube.weight S ≤ 2) : d S = 0 := by
  have hQ := multiAffine4_linearAugmented c₀ d
  have hr := linearAugmented_w3_eq_zero d hc₀ hc
  obtain ⟨a, ha, -⟩ := exists_lag_datum hc₀ d
  obtain ⟨-, hLi⟩ := (forwardRegular4_linearAugmented_iff c₀ d a).mp ha
  obtain ⟨j, hj⟩ := exists_false_insertNth_zero S hS2
  have ha' := (forwardRegular4_linearAugmented_update c₀ d a (lagLow S hS2)
    (fun h ↦ lagBase_ne_insertNth_zero S (congrArg Subtype.val h))
    (fun i h ↦ lagSingle_ne_insertNth_zero S hS1 i (congrArg Subtype.val h))
    (a (lagLow S hS2) + 1)).mpr ha
  have hA := agree4_of_consistent5 hQ hc ha
  have hA' := agree4_of_consistent5 hQ hc ha'
  obtain ⟨h0, hjj⟩ := top4_linearAugmented_perturb_low c₀ d hr a S hS1 hS2 hj
  rw [← hA' j, hjj, hA j, sub_self, eq_comm, div_eq_zero_iff, neg_eq_zero] at h0
  exact h0.resolve_right (hLi 0)

set_option maxRecDepth 5000 in
private theorem vertex4_weight_cases (m : Cube.Vertex 4)
    (h0 : m ≠ OppositeVertex4.vertex 0) (h15 : m ≠ OppositeVertex4.vertex 15) :
    (1 ≤ Cube.weight m ∧ Cube.weight m ≤ 2) ∨ ∃ k, m = lagW3 k := by
  revert m; decide

/-- Necessity (a) and (b) together: every coefficient off the base and the top vanishes. -/
private theorem linearAugmented_off_eq_zero [Infinite K] {c₀ : K} (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) (hc : Consistent5 (LinearAugmentedPair.residual c₀ d)) (m : Cube.Vertex 4)
    (h0 : m ≠ OppositeVertex4.vertex 0) (h15 : m ≠ OppositeVertex4.vertex 15) : d m = 0 := by
  rcases vertex4_weight_cases m h0 h15 with ⟨h1, h2⟩ | ⟨k, rfl⟩
  · exact linearAugmented_low_eq_zero d hc₀ hc m h1 h2
  · exact linearAugmented_w3_eq_zero d hc₀ hc k

/-- With every coefficient off the base and the top zero, the top of face `i` is
`-d₀ a_{i} / L_i`. -/
private theorem top4_linearAugmented_of_off (c₀ : K) (d : Cube.Vertex 4 → K)
    (hd : ∀ m, m ≠ OppositeVertex4.vertex 0 → m ≠ OppositeVertex4.vertex 15 → d m = 0)
    (a : Cube.InitialData 4 K) (i : Fin 5) :
    top4 (LinearAugmentedPair.residual c₀ d) a i =
      -(d (OppositeVertex4.vertex 0) * a (lagSingle i)) /
        (c₀ * a (lagSingle i) + d (OppositeVertex4.vertex 15)) := by
  unfold top4
  rw [solve4_linearAugmented, upper4_vertex_zero_eq,
    Finset.sum_eq_single_of_mem (OppositeVertex4.vertex 0)
      (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩)
      (fun m hm hne ↦ by rw [hd m hne (Finset.ne_of_mem_erase hm), zero_mul]),
    upper4_vertex_zero_eq]

/-- **Necessity (c)**: over an infinite field, if `c₀ ≠ 0` and `Q_{c₀,d}` is `Consistent5`,
then `d₀ d₁₅ = 0`. -/
theorem linearAugmented_base_mul_top_eq_zero [Infinite K] {c₀ : K} (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) (hc : Consistent5 (LinearAugmentedPair.residual c₀ d)) :
    d (OppositeVertex4.vertex 0) * d (OppositeVertex4.vertex 15) = 0 := by
  have hQ := multiAffine4_linearAugmented c₀ d
  have hd := linearAugmented_off_eq_zero d hc₀ hc
  obtain ⟨a, ha, hne⟩ := exists_lag_datum hc₀ d
  obtain ⟨-, hLi⟩ := (forwardRegular4_linearAugmented_iff c₀ d a).mp ha
  have h := agree4_of_consistent5 hQ hc ha 1
  rw [top4_linearAugmented_of_off c₀ d hd, top4_linearAugmented_of_off c₀ d hd,
    div_eq_div_iff (hLi 1) (hLi 0)] at h
  have h3 : d (OppositeVertex4.vertex 0) * d (OppositeVertex4.vertex 15) *
      (a (lagSingle 0) - a (lagSingle 1)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr (hne 0))

/-! ## The classification for `c₀ ≠ 0` -/

/-- **B2 on the 5-cube, `c₀ ≠ 0`**: over an infinite field, `Q_{c₀,d}` is `Consistent5` iff
every coefficient off the base and the top vanishes and `d₀ d₁₅ = 0`. The consistent members
`c₀ f₀ f₁₅ + d₀ f₀` and `(c₀ f₀ + d₁₅) f₁₅` are reducible with constant solve. Scope: this
family only; not a BHCC nonexistence statement beyond B2. -/
theorem consistent5_linearAugmented_full_iff [Infinite K] (c₀ : K) (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) :
    Consistent5 (LinearAugmentedPair.residual c₀ d) ↔
      (∀ m, m ≠ OppositeVertex4.vertex 0 → m ≠ OppositeVertex4.vertex 15 → d m = 0) ∧
        d (OppositeVertex4.vertex 0) * d (OppositeVertex4.vertex 15) = 0 := by
  constructor
  · intro hc
    exact ⟨linearAugmented_off_eq_zero d hc₀ hc, linearAugmented_base_mul_top_eq_zero d hc₀ hc⟩
  · rintro ⟨hd, hpt⟩
    by_cases ht : d (OppositeVertex4.vertex 15) = 0
    · refine (consistent5_linearAugmented_iff c₀ d hc₀ ht).mpr fun m hm ↦ ?_
      by_cases h15 : m = OppositeVertex4.vertex 15
      · rw [h15, ht]
      · exact hd m hm h15
    · have hp := (mul_eq_zero.mp hpt).resolve_right ht
      refine consistent5_linearAugmented_pair c₀ d ht fun m hm ↦ ?_
      by_cases h0 : m = OppositeVertex4.vertex 0
      · rw [h0, hp]
      · exact hd m h0 hm

/-! ## The linear branch `c₀ = 0` -/

/-- **No slope**: with `c₀ = 0` and `d₁₅ = 0` every slope vanishes, so `Q_{0,d}` is not
`Consistent5`. -/
theorem not_consistent5_linearAugmented_zero_zero (d : Cube.Vertex 4 → K)
    (ht : d (OppositeVertex4.vertex 15) = 0) :
    ¬ Consistent5 (LinearAugmentedPair.residual 0 d) := by
  intro hc
  obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_consistent5 (multiAffine4_linearAugmented 0 d) hc
  rw [slope4_linearAugmented, ht, zero_mul, add_zero] at hf
  exact hf rfl

/-- With `c₀ = 0` the residual is the linear form `∑_m d_m f_m`. -/
private theorem residual_zero (d : Cube.Vertex 4 → K) (f : Cube.Vertex 4 → K) :
    LinearAugmentedPair.residual 0 d f = ∑ m, d m * f m := by
  rw [LinearAugmentedPair.residual, zero_mul, zero_mul, zero_add]

/-- Splitting a sum over the 4-cube along coordinate `k`. -/
private theorem sum_vertex4_insertNth {M : Type*} [AddCommMonoid M] (k : Fin 4)
    (g : Cube.Vertex 4 → M) :
    ∑ v, g v = ∑ b : Bool, ∑ u : Fin 3 → Bool, g (Fin.insertNth k b u) := by
  rw [← (Fin.insertNthEquiv (fun _ ↦ Bool) k).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem insertNth_succ_insertNth (k : Fin 4) (s b : Bool) (u : Fin 3 → Bool) :
    (Fin.insertNth k.succ s (Fin.insertNth k b u) : Cube.Vertex 5) =
      Fin.insertNth k.castSucc b (Fin.insertNth k s u) := by
  revert k s b u; decide

/-- A rank-one coefficient splits along coordinate `k`. -/
private theorem rankOne_insertNth (t : K) (ρ : Fin 4 → K) (k : Fin 4) (b : Bool)
    (u : Fin 3 → Bool) :
    t * ∏ l, (if (Fin.insertNth k b u : Cube.Vertex 4) l then 1 else ρ l) =
      (if b then 1 else ρ k) *
        (t * ∏ l : Fin 3, (if u l then 1 else ρ (k.succAbove l))) := by
  rw [Fin.prod_univ_succAbove _ k, Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]
  ring

/-- **Adjacent faces of a rank-one linear form**: for `w_v = t ∏_l (v_l ? 1 : ρ_l)` and every
field `F` on the 5-cube, `U_k - U_{k+1} = ρ_k (L_{k+1} - L_k)` (`U`, `L` the upper and lower
face sums). -/
private theorem rankOne_adjacent (t : K) (ρ : Fin 4 → K) (F : Cube.Vertex 5 → K) (k : Fin 4) :
    (∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) *
          F (Fin.insertNth k.castSucc true v)) -
        ∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) *
          F (Fin.insertNth k.succ true v) =
      ρ k * ((∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) *
          F (Fin.insertNth k.succ false v)) -
        ∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) *
          F (Fin.insertNth k.castSucc false v)) := by
  set C : (Fin 3 → Bool) → K := fun u ↦ t * ∏ l : Fin 3, (if u l then 1 else ρ (k.succAbove l))
  set G : Bool → Bool → K := fun p q ↦
    ∑ u : Fin 3 → Bool, C u * F (Fin.insertNth k.castSucc p (Fin.insertNth k q u))
  have hc : ∀ s, ∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) *
      F (Fin.insertNth k.castSucc s v) = ρ k * G s false + G s true := fun s ↦ by
    rw [sum_vertex4_insertNth k, Fintype.sum_bool]
    simp only [rankOne_insertNth, ite_true, Bool.false_eq_true, ite_false, G, mul_assoc,
      Finset.mul_sum, one_mul]
    rw [add_comm]
    simp only [C, mul_assoc]
  have hs : ∀ s, ∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) *
      F (Fin.insertNth k.succ s v) = ρ k * G false s + G true s := fun s ↦ by
    rw [sum_vertex4_insertNth k, Fintype.sum_bool]
    simp only [rankOne_insertNth, insertNth_succ_insertNth, ite_true, Bool.false_eq_true,
      ite_false, G, mul_assoc, Finset.mul_sum, one_mul]
    rw [add_comm]
    simp only [C, mul_assoc]
  rw [hc, hc, hs, hs]
  ring

/-- **The linear branch, sufficiency**: over an infinite field, with `c₀ = 0`, `t = d₁₅ ≠ 0` and
the rank-one coefficients `d_v = t ∏_{v_k = false} (r_k / t)` (`r_k = d(lagW3 k)`), every datum
is forward-regular and agreeing, so `Q_{0,d}` is `Consistent5`. -/
theorem consistent5_linearAugmented_rankOne [Infinite K] (d : Cube.Vertex 4 → K)
    (ht : d (OppositeVertex4.vertex 15) ≠ 0)
    (hd : ∀ v, d v = d (OppositeVertex4.vertex 15) *
      ∏ l, (if v l then 1 else d (lagW3 l) / d (OppositeVertex4.vertex 15))) :
    Consistent5 (LinearAugmentedPair.residual 0 d) := by
  set t := d (OppositeVertex4.vertex (n := 4) 15)
  set ρ : Fin 4 → K := fun l ↦ d (lagW3 l) / t
  set Q := LinearAugmentedPair.residual (0 : K) d
  have hQ : MultiAffine4 Q := multiAffine4_linearAugmented 0 d
  have hreg : ∀ a, ForwardRegular4 Q a := fun a ↦
    (forwardRegular4_linearAugmented_iff 0 d a).mpr
      ⟨by rw [zero_mul, zero_add]; exact ht, fun i ↦ by rw [zero_mul, zero_add]; exact ht⟩
  have hface : ∀ (F : Cube.Vertex 5 → K) (i : Fin 5) (s : Bool),
      Q (fun v ↦ F (Fin.insertNth i s v)) =
        ∑ v : Cube.Vertex 4, (t * ∏ l, (if v l then 1 else ρ l)) * F (Fin.insertNth i s v) :=
    fun F i s ↦ by
      rw [show Q = LinearAugmentedPair.residual 0 d from rfl, residual_zero]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hd v]
  have hagree : ∀ a, Agree4 Q a := by
    intro a
    have hlow : ∀ i, Q (fun v ↦ fill4 Q a (Fin.insertNth i false v)) = 0 := fun i ↦ by
      rw [lowerFace_eq (fill4_extends Q a) i]
      have hne : Fin.insertNth i false top4V ≠ top5V := fun h ↦
        Bool.false_ne_true ((insertNth_eq_top5_iff i false top4V).1 h).1
      rw [fill4, update_of_ne hne, ext1_lowerTop]
      exact (solve4_spec hQ _ ((hreg a).1 i) _).2 rfl
    have hoff : ∀ x, x ≠ top5V → fill4 Q a x = ext1 Q a x := fun x hx ↦ update_of_ne hx _ _
    have hup : ∀ i, Q (fun v ↦ fill4 Q a (Fin.insertNth i true v)) =
        Q (update (upper4 Q a i) top4V (top4 Q a 0)) := fun i ↦ by
      rw [upperFace_eq hoff i, fill4, update_self]
    have hU0 : Q (fun v ↦ fill4 Q a (Fin.insertNth 0 true v)) = 0 := by
      rw [hup]
      exact (solve4_spec hQ _ ((hreg a).2 0) _).2 rfl
    have hstep : ∀ k : Fin 4, Q (fun v ↦ fill4 Q a (Fin.insertNth k.succ true v)) =
        Q (fun v ↦ fill4 Q a (Fin.insertNth k.castSucc true v)) := fun k ↦ by
      have h := rankOne_adjacent t ρ (fill4 Q a) k
      rw [← hface, ← hface, ← hface, ← hface, hlow, hlow, sub_zero, mul_zero,
        sub_eq_zero] at h
      exact h.symm
    have hU : ∀ i, Q (fun v ↦ fill4 Q a (Fin.insertNth i true v)) = 0 := by
      have h1 : Q (fun v ↦ fill4 Q a (Fin.insertNth 1 true v)) = 0 := (hstep 0).trans hU0
      have h2 : Q (fun v ↦ fill4 Q a (Fin.insertNth 2 true v)) = 0 := (hstep 1).trans h1
      have h3 : Q (fun v ↦ fill4 Q a (Fin.insertNth 3 true v)) = 0 := (hstep 2).trans h2
      have h4 : Q (fun v ↦ fill4 Q a (Fin.insertNth 4 true v)) = 0 := (hstep 3).trans h3
      intro i
      fin_cases i
      exacts [hU0, h1, h2, h3, h4]
    intro i
    have h := hU i
    rw [hup] at h
    exact ((solve4_spec hQ _ ((hreg a).2 i) _).1 h).symm
  refine consistent5_of_genericAgree4 hQ ⟨regPoly4 Q, fun h ↦ ?_, fun a _ ↦ ⟨hreg a, hagree a⟩⟩
  have h1 := (eval_regPoly4_ne_zero_iff hQ (0 : Cube.InitialData 4 K)).mpr (hreg 0)
  rw [h, map_zero] at h1
  exact h1 rfl

/-! ### Necessity in the linear branch -/

/-- The entry change of an upper face under `a_T ↦ a_T + 1`, for any `Q`. -/
private theorem upper4_update_sub_gen (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (T : Cube.InitialVertex 4) (u : Fin 5) (m : Cube.Vertex 4) :
    upper4 Q (update a T (a T + 1)) u m - upper4 Q a u m =
      if Cube.weight (Fin.insertNth u true m) < 4 then
        (if Fin.insertNth u true m = T.val then 1 else 0)
      else if Cube.weight (Fin.insertNth u true m) = 4 then
        lowerVal4 Q (update a T (a T + 1)) (missCoord (Fin.insertNth u true m)) -
          lowerVal4 Q a (missCoord (Fin.insertNth u true m))
      else 0 := by
  unfold upper4 ext1
  by_cases h1 : Cube.weight (Fin.insertNth u true m) < 4
  · rw [dif_pos h1, dif_pos h1, if_pos h1]
    by_cases h2 : Fin.insertNth u true m = T.val
    · rw [if_pos h2, show (⟨_, h1⟩ : Cube.InitialVertex 4) = T from Subtype.ext h2,
        update_self]
      ring
    · rw [if_neg h2, update_of_ne (fun h ↦ h2 (congrArg Subtype.val h))]
      ring
  · rw [dif_neg h1, dif_neg h1, if_neg h1]
    by_cases h2 : Cube.weight (Fin.insertNth u true m) = 4
    · rw [if_pos h2, if_pos h2, if_pos h2]
    · rw [if_neg h2, if_neg h2, if_neg h2, sub_self]

/-- With `c₀ = 0` every slope is `d₁₅`, so the solve is linear in the whole face. -/
private theorem solve4_linearAugmented_zero_sub (d : Cube.Vertex 4 → K)
    (F F' : Cube.Vertex 4 → K) :
    solve4 (LinearAugmentedPair.residual 0 d) F' - solve4 (LinearAugmentedPair.residual 0 d) F =
      -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15), d m * (F' m - F m)) /
        d (OppositeVertex4.vertex 15) := by
  rw [solve4_linearAugmented, solve4_linearAugmented, zero_mul, zero_mul, zero_add]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem weight_insertNth_castSucc_lt (k : Fin 4) (v : Cube.Vertex 4)
    (hv : Cube.weight v ≤ 2) : Cube.weight (Fin.insertNth k.castSucc true v : Cube.Vertex 5) < 4 := by
  revert k v; decide

private theorem weight_insertNth_castSucc_succ (k : Fin 4) (m : Cube.Vertex 4) :
    Cube.weight (Fin.insertNth k.castSucc true m : Cube.Vertex 5) =
      Cube.weight (Fin.insertNth k.succ true m : Cube.Vertex 5) := by
  revert k m; decide

private theorem insertNth_castSucc_true_succ (k : Fin 4) (v : Cube.Vertex 4) (hv : v k = false) :
    (Fin.insertNth k.castSucc true v : Cube.Vertex 5) k.succ = false := by
  revert k v; decide

private theorem missCoord_castSucc_succ (k : Fin 4) (m : Cube.Vertex 4) (hm : m ≠ lagW3 k)
    (hw : Cube.weight (Fin.insertNth k.castSucc true m : Cube.Vertex 5) = 4) :
    missCoord (Fin.insertNth k.castSucc true m) = missCoord (Fin.insertNth k.succ true m) := by
  revert k m; decide

private theorem lagW3_facts (k : Fin 4) :
    Cube.weight (Fin.insertNth k.castSucc true (lagW3 k) : Cube.Vertex 5) = 4 ∧
      missCoord (Fin.insertNth k.castSucc true (lagW3 k)) = k.succ ∧
      Cube.weight (Fin.insertNth k.succ true (lagW3 k) : Cube.Vertex 5) = 4 ∧
      missCoord (Fin.insertNth k.succ true (lagW3 k)) = k.castSucc := by
  revert k; decide

private theorem ne_lagW3_of_weight (k : Fin 4) (v : Cube.Vertex 4) (hv : Cube.weight v ≤ 2) :
    v ≠ lagW3 k := by
  revert k v; decide

private theorem insertNth_succ_false_eq (k : Fin 4) (v m : Cube.Vertex 4) (hv : v k = false) :
    (Fin.insertNth k.succ false m : Cube.Vertex 5) = Fin.insertNth k.castSucc true v ↔
      m = update v k true := by
  revert k v m; decide

private theorem update_true_ne_vertex15 (k : Fin 4) (v : Cube.Vertex 4)
    (hv : Cube.weight v ≤ 2) : update v k true ≠ OppositeVertex4.vertex (n := 4) 15 := by
  revert k v; decide

private theorem ne_vertex15_of_weight (v : Cube.Vertex 4) (hv : Cube.weight v ≤ 2) :
    v ≠ OppositeVertex4.vertex (n := 4) 15 := by
  revert v; decide

/-- Pointwise difference of the entry changes of upper faces `k` and `k + 1` when the
perturbed vertex is `insertNth k true v` (`v_k = false`, `wt v ≤ 2`); `g` stands for the
changes of the lower values. -/
private theorem upper_diff_pointwise (k : Fin 4) (v : Cube.Vertex 4) (hvk : v k = false)
    (hv : Cube.weight v ≤ 2) (g : Fin 5 → K) (m : Cube.Vertex 4) :
    ((if Cube.weight (Fin.insertNth k.castSucc true m : Cube.Vertex 5) < 4 then
        (if (Fin.insertNth k.castSucc true m : Cube.Vertex 5) =
          Fin.insertNth k.castSucc true v then (1 : K) else 0)
      else if Cube.weight (Fin.insertNth k.castSucc true m : Cube.Vertex 5) = 4 then
        g (missCoord (Fin.insertNth k.castSucc true m)) else 0) -
      (if Cube.weight (Fin.insertNth k.succ true m : Cube.Vertex 5) < 4 then
        (if (Fin.insertNth k.succ true m : Cube.Vertex 5) =
          Fin.insertNth k.castSucc true v then (1 : K) else 0)
      else if Cube.weight (Fin.insertNth k.succ true m : Cube.Vertex 5) = 4 then
        g (missCoord (Fin.insertNth k.succ true m)) else 0)) =
      (if m = v then 1 else 0) + (if m = lagW3 k then g k.succ - g k.castSucc else 0) := by
  have hj : ∀ m : Cube.Vertex 4,
      (Fin.insertNth k.succ true m : Cube.Vertex 5) ≠ Fin.insertNth k.castSucc true v := by
    intro m h
    have h' := congrFun h k.succ
    rw [Fin.insertNth_apply_same, insertNth_castSucc_true_succ k v hvk] at h'
    exact Bool.noConfusion h'
  have hinj : (Fin.insertNth k.castSucc true m : Cube.Vertex 5) =
      Fin.insertNth k.castSucc true v ↔ m = v := by
    constructor
    · intro h
      simpa using congrArg (Fin.removeNth k.castSucc) h
    · rintro rfl
      rfl
  by_cases hm : m = lagW3 k
  · subst hm
    obtain ⟨h1, h2, h3, h4⟩ := lagW3_facts k
    have hv' := (ne_lagW3_of_weight k v hv).symm
    rw [if_neg (by omega), if_pos h1, h2, if_neg (by omega), if_pos h3, h4, if_neg hv',
      if_pos rfl, zero_add]
  · rw [if_neg hm, add_zero]
    by_cases hw : Cube.weight (Fin.insertNth k.castSucc true m : Cube.Vertex 5) < 4
    · have hw' := hw
      rw [weight_insertNth_castSucc_succ] at hw'
      rw [if_pos hw, if_pos hw', if_neg (hj m), sub_zero]
      exact if_congr hinj rfl rfl
    · have hw' := hw
      rw [weight_insertNth_castSucc_succ] at hw'
      have hmv : m ≠ v := fun h ↦ hw (h ▸ weight_insertNth_castSucc_lt k v hv)
      rw [if_neg hw, if_neg hw', if_neg hmv]
      by_cases h4 : Cube.weight (Fin.insertNth k.castSucc true m : Cube.Vertex 5) = 4
      · have h4' := h4
        rw [weight_insertNth_castSucc_succ] at h4'
        rw [if_pos h4, if_pos h4', missCoord_castSucc_succ k m hm h4, sub_self]
      · have h4' := h4
        rw [weight_insertNth_castSucc_succ] at h4'
        rw [if_neg h4, if_neg h4', sub_self]

/-- **The linear branch, the adjacent relation**: over an infinite field, if `Q_{0,d}` is
`Consistent5` with `t = d₁₅ ≠ 0`, then `t d_v = r_k d_{v[k := true]}` whenever `v_k = false`. -/
theorem linearAugmented_linear_relation [Infinite K] (d : Cube.Vertex 4 → K)
    (ht : d (OppositeVertex4.vertex 15) ≠ 0)
    (hc : Consistent5 (LinearAugmentedPair.residual 0 d)) (k : Fin 4) (v : Cube.Vertex 4)
    (hvk : v k = false) :
    d (OppositeVertex4.vertex 15) * d v = d (lagW3 k) * d (update v k true) := by
  set t := d (OppositeVertex4.vertex (n := 4) 15)
  by_cases hv : Cube.weight v ≤ 2
  swap
  · -- `v` has weight three, so it is `lagW3 k` and `v[k := true]` is the top.
    have h : v = lagW3 k ∧ update v k true = OppositeVertex4.vertex (n := 4) 15 := by
      revert k v; decide
    rw [h.2, h.1, mul_comm]
  set Q := LinearAugmentedPair.residual (0 : K) d
  have hQ : MultiAffine4 Q := multiAffine4_linearAugmented 0 d
  have hreg : ∀ a, ForwardRegular4 Q a := fun a ↦
    (forwardRegular4_linearAugmented_iff 0 d a).mpr
      ⟨by rw [zero_mul, zero_add]; exact ht, fun i ↦ by rw [zero_mul, zero_add]; exact ht⟩
  set T : Cube.InitialVertex 4 :=
    ⟨Fin.insertNth k.castSucc true v, weight_insertNth_castSucc_lt k v hv⟩
  set a : Cube.InitialData 4 K := 0
  set a' := update a T (a T + 1)
  have hA := agree4_of_consistent5 hQ hc (hreg a)
  have hA' := agree4_of_consistent5 hQ hc (hreg a')
  -- the lower-value changes
  set g : Fin 5 → K := fun l ↦ lowerVal4 Q a' l - lowerVal4 Q a l
  have hg : ∀ l, g l = -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15),
      d m * if Fin.insertNth l false m = T.val then 1 else 0) / t := fun l ↦ by
    simp only [g, lowerVal4]
    rw [solve4_linearAugmented_zero_sub]
    simp only [a', lower4_update_sub]
    rfl
  have hgi : g k.castSucc = 0 := by
    rw [hg, Finset.sum_eq_zero fun m _ ↦ ?_, neg_zero, zero_div]
    rw [if_neg, mul_zero]
    intro h
    have h' := congrFun h k.castSucc
    simp only [T, Fin.insertNth_apply_same] at h'
    exact Bool.noConfusion h'
  have hgj : g k.succ = -d (update v k true) / t := by
    rw [hg]
    simp only [T, insertNth_succ_false_eq k v _ hvk, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' _ _ d, if_pos (Finset.mem_erase.mpr
      ⟨update_true_ne_vertex15 k v hv, Finset.mem_univ _⟩)]
  -- the top changes
  have htop : ∀ u, top4 Q a' u - top4 Q a u =
      -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15),
        d m * (upper4 Q a' u m - upper4 Q a u m)) / t := fun u ↦ by
    unfold top4
    rw [solve4_linearAugmented_zero_sub]
  have hdiff : (top4 Q a' k.castSucc - top4 Q a k.castSucc) -
      (top4 Q a' k.succ - top4 Q a k.succ) = 0 := by
    rw [hA' k.castSucc, hA k.castSucc, hA' k.succ, hA k.succ]
    ring
  rw [htop, htop] at hdiff
  have hsum : ∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15),
      d m * ((upper4 Q a' k.castSucc m - upper4 Q a k.castSucc m) -
        (upper4 Q a' k.succ m - upper4 Q a k.succ m)) =
      d v + d (lagW3 k) * (g k.succ - g k.castSucc) := by
    have hpt : ∀ m, (upper4 Q a' k.castSucc m - upper4 Q a k.castSucc m) -
        (upper4 Q a' k.succ m - upper4 Q a k.succ m) =
        (if m = v then 1 else 0) + (if m = lagW3 k then g k.succ - g k.castSucc else 0) :=
      fun m ↦ by
        simp only [a', upper4_update_sub_gen]
        exact upper_diff_pointwise k v hvk hv g m
    simp only [hpt, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' _ _ d, Finset.sum_ite_eq' _ _ (fun m ↦ d m * _),
      if_pos (Finset.mem_erase.mpr ⟨ne_vertex15_of_weight v hv, Finset.mem_univ _⟩),
      if_pos (Finset.mem_erase.mpr ⟨lagW3_ne_vertex15 k, Finset.mem_univ _⟩)]
  have h2 : -(∑ m ∈ Finset.univ.erase (OppositeVertex4.vertex (n := 4) 15),
      d m * ((upper4 Q a' k.castSucc m - upper4 Q a k.castSucc m) -
        (upper4 Q a' k.succ m - upper4 Q a k.succ m))) / t = 0 := by
    rw [← hdiff]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsum, hgi, hgj, div_eq_zero_iff, neg_eq_zero] at h2
  have h3 := h2.resolve_right ht
  field_simp at h3
  linear_combination h3

/-- Iterating the adjacent relation from `d₁₅ = t` gives the rank-one formula. -/
private theorem rankOne_of_relation (d : Cube.Vertex 4 → K)
    (ht : d (OppositeVertex4.vertex 15) ≠ 0)
    (hrel : ∀ (k : Fin 4) (v : Cube.Vertex 4), v k = false →
      d (OppositeVertex4.vertex 15) * d v = d (lagW3 k) * d (update v k true)) (v : Cube.Vertex 4) :
    d v = d (OppositeVertex4.vertex 15) *
      ∏ l, (if v l then 1 else d (lagW3 l) / d (OppositeVertex4.vertex 15)) := by
  set t := d (OppositeVertex4.vertex (n := 4) 15)
  suffices h : ∀ n, ∀ v : Cube.Vertex 4, (Finset.univ.filter fun l ↦ v l = false).card = n →
      d v = t * ∏ l, (if v l then 1 else d (lagW3 l) / t) from h _ v rfl
  intro n
  induction n with
  | zero =>
    intro v hv
    have hall : ∀ l, v l = true := fun l ↦ by
      have h := Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hv) (Finset.mem_univ l)
      simpa using h
    have hv' : v = OppositeVertex4.vertex (n := 4) 15 := by
      rw [← top4V_eq_vertex]
      funext l
      exact hall l
    simp only [hall, ite_true, Finset.prod_const_one, mul_one]
    rw [hv']
  | succ n ih =>
    intro v hv
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      fun l ↦ v l = false).card)
    have hvk : v k = false := (Finset.mem_filter.mp hk).2
    have hcard : (Finset.univ.filter fun l ↦ update v k true l = false).card = n := by
      have he : (Finset.univ.filter fun l ↦ update v k true l = false) =
          (Finset.univ.filter fun l ↦ v l = false).erase k := by
        ext l
        by_cases hl : l = k
        · subst hl
          simp
        · simp [hl]
      rw [he, Finset.card_erase_of_mem hk, hv]
      rfl
    have h1 := ih _ hcard
    have h2 := hrel k v hvk
    have hdv : d v = d (lagW3 k) / t * d (update v k true) := by
      field_simp
      linear_combination h2
    rw [hdv, h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), update_self, hvk,
      Finset.prod_congr rfl fun l hl ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hl)]]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

/-- **The linear branch, `c₀ = 0`, rank one**: over an infinite field, with `t = d₁₅ ≠ 0`,
`Q_{0,d}` is `Consistent5` iff `d_v = t ∏_{v_k = false} (r_k / t)` for every vertex `v`
(`r_k = d(lagW3 k)`). These members are linear; with `not_consistent5_linearAugmented_zero_zero`
and `consistent5_linearAugmented_full_iff` this decides `Consistent5` on the whole B2 family.
Scope: B2 only; not a BHCC nonexistence statement beyond B2. -/
theorem consistent5_linearAugmented_linear_iff [Infinite K] (d : Cube.Vertex 4 → K)
    (ht : d (OppositeVertex4.vertex 15) ≠ 0) :
    Consistent5 (LinearAugmentedPair.residual 0 d) ↔
      ∀ v, d v = d (OppositeVertex4.vertex 15) *
        ∏ l, (if v l then 1 else d (lagW3 l) / d (OppositeVertex4.vertex 15)) :=
  ⟨fun hc ↦ rankOne_of_relation d ht (linearAugmented_linear_relation d ht hc),
    consistent5_linearAugmented_rankOne d ht⟩

end IntegrableSystems.BHCC
