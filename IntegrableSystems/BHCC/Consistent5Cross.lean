module

public import IntegrableSystems.BHCC.Certificates4Converse

/-!
# Consistency on the 5-cube forces every cleared cross to vanish

`BHCC/Certificates4` characterizes `GenericAgree4` by `G₄ ≠ 0` and `C₄(i, 0) = 0`, and
`BHCC/Certificates4Converse` shows that `Consistent5` does not imply `GenericAgree4` (an upper
slope can vanish identically). This file proves:

* `cross4_eval_eq_zero_of_satisfiesFaces`: any field; if every lower slope at `a` is nonzero and
  some configuration on the 5-cube extends `a` and satisfies all ten faces, then every cleared
  cross `C₄(i, j)` vanishes at `a` (no upper slope is assumed nonzero);
* `crossPoly4_eq_zero_of_consistent5`: over an infinite field, `Consistent5 Q` forces every
  `C₄(i, j)` to be the zero polynomial;
* `not_consistent5_of_cross4_eval_ne_zero`: one nonzero cross value excludes `Consistent5`;
* `consistent5_iff_lower_and_pivot`: over an infinite field, `Consistent5 Q` iff every lower
  slope polynomial is nonzero and some pivot `k` has `A'_k ≠ 0` and `C₄(i, k) = 0` for all `i`;
* `diamondQ`, `multiAffine4_diamondQ`, `not_consistent5_diamondQ`, `crossPoly4_diamondQ_zero`:
  the reducible `Q⋄ = (u₀₁₂₃ - u₀₁)(u₀ - u₀₁₂)` is not consistent (characteristic zero) although
  `C₄(i, 0) = 0` for all `i` (infinite field), so the pivot must have `A'_k ≠ 0`;
* `upperA4_diamondQ_zero`, `upperB4_diamondQ_zero` (infinite field: `A'_0 = B'_0 = 0`),
  `upperA4_diamondQ_two_ne_zero` (any field: `A'_2 ≠ 0`), `not_consistent5_diamondQ_of_ne` and
  `not_consistent5_diamondQ_infinite` (`¬ Consistent5 Q⋄` over every infinite field).

Scope: a transfer tool and an exact criterion. It does not transfer exclusions whose only
reason is `regPoly4 = 0` (`counterQ` is consistent with `G₄ = 0`), classifies no equation, and
is not a BHCC result.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K] {Q : (Cube.Vertex 4 → K) → K}

/-! ## Face-satisfying extensions -/

/-- A face-satisfying extension of data with nonzero lower slopes equals `ext1` off the
all-true vertex. -/
theorem eq_ext1_of_satisfiesFaces (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K}
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) {p : Fin 5 → Unit} {F : Cube.Vertex 5 → K}
    (hext : ∀ v : Cube.InitialVertex 4, F v.val = a v)
    (hF : Cube.SatisfiesFaces (equation Q) p F) :
    ∀ x, x ≠ top5V → F x = ext1 Q a x := by
  have hval (k : Fin 5) : F (Fin.insertNth k false top4V) = lowerVal4 Q a k := by
    have h : Q (fun v ↦ F (Fin.insertNth k false v)) = 0 := hF k false
    rw [lowerFace_eq hext k] at h
    exact (solve4_spec hQ _ (hlow k) _).1 h
  intro x hx
  rcases weight_cases x with h3 | h4 | h5
  · rw [hext ⟨x, h3⟩, ext1_of_lt Q a ⟨x, h3⟩]
  · rw [eq_insertNth_missCoord x h4, hval, ext1_lowerTop]
  · exact absurd h5 hx

/-- An upper face with top value `t`, multiplied by the clearing scale, is `B'_i + t A'_i`. -/
theorem upperScale4_mul_upper_update (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K)
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) (i : Fin 5) (t : K) :
    upperScale4 Q a i * Q (update (upper4 Q a i) top4V t) =
      eval a (upperB4 Q i) + t * eval a (upperA4 Q i) := by
  rw [eval_upperB4 hQ a hlow, eval_upperA4 hQ a hlow, hQ, slope4, upper4_update_top]
  ring

/-! ## Consistency kills every cross -/

/-- **Pointwise cross identity** (any field): if every lower slope at `a` is nonzero and some
configuration `F` extends `a` and satisfies all ten faces, then `C₄(i, j)` vanishes at `a` for
all `i, j`. No upper slope is assumed nonzero. -/
theorem cross4_eval_eq_zero_of_satisfiesFaces
    (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K}
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0)
    {p : Fin 5 → Unit} {F : Cube.Vertex 5 → K}
    (hext : ∀ v : Cube.InitialVertex 4, F v.val = a v)
    (hF : Cube.SatisfiesFaces (equation Q) p F)
    (i j : Fin 5) : eval a (crossPoly4 Q i j) = 0 := by
  have hoff := eq_ext1_of_satisfiesFaces hQ hlow hext hF
  have hcleared (k : Fin 5) :
      eval a (upperB4 Q k) + F top5V * eval a (upperA4 Q k) = 0 := by
    have h : Q (fun v ↦ F (Fin.insertNth k true v)) = 0 := hF k true
    rw [upperFace_eq hoff k] at h
    rw [← upperScale4_mul_upper_update hQ a hlow, h, mul_zero]
  rw [crossPoly4, map_sub, map_mul, map_mul]
  linear_combination
    eval a (upperA4 Q j) * hcleared i - eval a (upperA4 Q i) * hcleared j

/-- **Consistency kills every cross**: over an infinite field, for multiaffine `Q`,
`Consistent5 Q` forces `C₄(i, j) = 0` for all `i, j`. Scope: a necessary condition; it says
nothing when the obstruction is `regPoly4 = 0`, and it is not a BHCC result. -/
theorem crossPoly4_eq_zero_of_consistent5 [Infinite K]
    (hQ : MultiAffine4 Q) (hc : Consistent5 Q) (i j : Fin 5) :
    crossPoly4 Q i j = 0 := by
  have hA := lowerA4_ne_zero_of_consistent5 hQ hc
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  have hh : h ≠ 0 := by
    rintro rfl
    simp at ha₀
  have hprod : h * ∏ k, lowerA4 Q k ≠ 0 :=
    mul_ne_zero hh (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k)
  apply CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod
  intro a ha
  rw [map_mul, map_prod] at ha
  have hl : ∀ k, slope4 Q (lower4 a k) ≠ 0 := fun k ↦ by
    rw [← eval_lowerA4 hQ]
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ha)) k (Finset.mem_univ _)
  obtain ⟨F, ⟨hext, hF⟩, _⟩ := hcons (fun _ ↦ ()) a (left_ne_zero_of_mul ha)
  exact cross4_eval_eq_zero_of_satisfiesFaces hQ hl hext hF i j

/-- **Exclusion by one nonzero cross value**: over an infinite field, for multiaffine `Q`, a
nonzero value of some `C₄(i, j)` at any datum (no regularity required) excludes
`Consistent5 Q`. -/
theorem not_consistent5_of_cross4_eval_ne_zero [Infinite K]
    (hQ : MultiAffine4 Q) (a : Cube.InitialData 4 K) (i j : Fin 5)
    (hC : eval a (crossPoly4 Q i j) ≠ 0) : ¬ Consistent5 Q := by
  intro hc
  apply hC
  rw [crossPoly4_eq_zero_of_consistent5 hQ hc i j, map_zero]

/-! ## The pivot criterion -/

/-- **Pivot chart**: at data with nonzero lower slopes and `eval_a A'_k ≠ 0`, if every
`C₄(i, k)` vanishes at `a`, the face equations have exactly one extension of `a`
(`ext1` with top `top4 Q a k`). -/
theorem existsUnique_of_pivot (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K}
    (hlow : ∀ j, slope4 Q (lower4 a j) ≠ 0) {k : Fin 5} (hk : eval a (upperA4 Q k) ≠ 0)
    (hC : ∀ i, eval a (crossPoly4 Q i k) = 0) (p : Fin 5 → Unit) :
    ∃! F : Cube.Vertex 5 → K, (∀ v : Cube.InitialVertex 4, F v.val = a v) ∧
      Cube.SatisfiesFaces (equation Q) p F := by
  have hsk : slope4 Q (upper4 Q a k) ≠ 0 := by
    rw [eval_upperA4 hQ a hlow] at hk
    exact right_ne_zero_of_mul hk
  set t := top4 Q a k with ht
  have hext : ∀ v : Cube.InitialVertex 4, update (ext1 Q a) top5V t v.val = a v := fun v ↦ by
    rw [update_of_ne (initialVertex_ne_top5 v), ext1_of_lt]
  refine ⟨update (ext1 Q a) top5V t, ⟨hext, fun i b ↦ ?_⟩, ?_⟩
  · cases b
    · show Q (fun v ↦ update (ext1 Q a) top5V t (Fin.insertNth i false v)) = 0
      rw [lowerFace_eq hext i]
      have hne : Fin.insertNth i false top4V ≠ top5V := fun h ↦
        Bool.false_ne_true ((insertNth_eq_top5_iff i false top4V).1 h).1
      rw [update_of_ne hne, ext1_lowerTop]
      exact (solve4_spec hQ _ (hlow i) _).2 rfl
    · show Q (fun v ↦ update (ext1 Q a) top5V t (Fin.insertNth i true v)) = 0
      have hoff : ∀ x, x ≠ top5V → update (ext1 Q a) top5V t x = ext1 Q a x :=
        fun x hx ↦ update_of_ne hx _ _
      rw [upperFace_eq hoff i, update_self]
      have hmul := upperScale4_mul_upper_update hQ a hlow i t
      have hti : t * eval a (upperA4 Q k) = -eval a (upperB4 Q k) := by
        rw [ht, top4_eq_cert hQ a hlow, div_mul_cancel₀ _ hk]
      have hCi := hC i
      rw [crossPoly4, map_sub, map_mul, map_mul] at hCi
      have hzero : eval a (upperB4 Q i) + t * eval a (upperA4 Q i) = 0 := by
        apply mul_left_cancel₀ hk
        linear_combination hCi + eval a (upperA4 Q i) * hti
      rw [hzero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (upperScale4_ne_zero hQ a hlow i)
  · rintro G ⟨hGext, hG⟩
    have hoff := eq_ext1_of_satisfiesFaces hQ hlow hGext hG
    have htop : G top5V = t := by
      have h : Q (fun v ↦ G (Fin.insertNth k true v)) = 0 := hG k true
      rw [upperFace_eq hoff k] at h
      exact (solve4_spec hQ _ hsk _).1 h
    funext x
    by_cases hx : x = top5V
    · subst hx; rw [update_self, htop]
    · rw [update_of_ne hx, hoff x hx]

/-- **Pivot criterion for consistency**: over an infinite field, for multiaffine `Q`,
`Consistent5 Q` iff every lower slope polynomial `A_j` is nonzero and some pivot `k` has
`A'_k ≠ 0` and `C₄(i, k) = 0` for all `i`. Scope: an exact polynomial criterion (a union of
five pivot charts, witness `(∏ A_j) A'_k`); it does not redefine `GenericAgree4`, classifies no
equation, and is not a BHCC result. -/
theorem consistent5_iff_lower_and_pivot [Infinite K] (hQ : MultiAffine4 Q) :
    Consistent5 Q ↔ (∀ j, lowerA4 Q j ≠ 0) ∧
      ∃ k, upperA4 Q k ≠ 0 ∧ ∀ i, crossPoly4 Q i k = 0 := by
  constructor
  · intro hc
    obtain ⟨k, hk⟩ := exists_upperA4_ne_zero_of_consistent5 hQ hc
    exact ⟨lowerA4_ne_zero_of_consistent5 hQ hc, k, hk,
      fun i ↦ crossPoly4_eq_zero_of_consistent5 hQ hc i k⟩
  · rintro ⟨hA, k, hk, hC⟩
    have hg : (∏ j, lowerA4 Q j) * upperA4 Q k ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j) hk
    refine ⟨(∏ j, lowerA4 Q j) * upperA4 Q k, CubeType.exists_eval_ne_zero_iff.mpr hg, ?_⟩
    intro p a ha
    rw [map_mul, map_prod] at ha
    have hl : ∀ j, slope4 Q (lower4 a j) ≠ 0 := fun j ↦ by
      rw [← eval_lowerA4 hQ]
      exact (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul ha)) j (Finset.mem_univ _)
    exact existsUnique_of_pivot hQ hl (right_ne_zero_of_mul ha)
      (fun i ↦ by rw [hC i, map_zero]) p

/-! ## A reducible example: a zero-slope pivot does not certify consistency -/

/-- The vertex `{0}` of the 4-cube. -/
def dmV0 : Cube.Vertex 4 := ![true, false, false, false]

variable (K) in
/-- **The diamond equation** `Q⋄ = (u₀₁₂₃ - u₀₁)(u₀ - u₀₁₂)`, a vertex written as the set of its
true coordinates. It is reducible, reads four of the sixteen vertices, and no admissibility is
claimed. -/
def diamondQ (u : Cube.Vertex 4 → K) : K :=
  (u top4V - u cqV01) * (u dmV0 - u cqV012)

/-- `Q⋄` is multiaffine. -/
theorem multiAffine4_diamondQ : MultiAffine4 (diamondQ K) := by
  have e1 : cqV012 ≠ top4V := by decide
  have e2 : cqV01 ≠ top4V := by decide
  have e3 : dmV0 ≠ top4V := by decide
  have e4 : cqV01 ≠ cqV012 := by decide
  have e5 : dmV0 ≠ cqV012 := by decide
  have e6 : dmV0 ≠ cqV01 := by decide
  intro f v y
  simp only [diamondQ, update_apply]
  split_ifs <;> subst_vars <;> first | ring1 | (exfalso; simp_all)

/-- The slope of `Q⋄` in its top argument is its second factor. -/
theorem slope4_diamondQ (f : Cube.Vertex 4 → K) :
    slope4 (diamondQ K) f = f dmV0 - f cqV012 := by
  simp only [slope4, diamondQ, update_self, update_of_ne (by decide : cqV012 ≠ top4V),
    update_of_ne (by decide : cqV01 ≠ top4V), update_of_ne (by decide : dmV0 ≠ top4V)]
  ring

/-- Where the slope of `Q⋄` is nonzero, the solved top is the value at `{0, 1}`. -/
theorem solve4_diamondQ (f : Cube.Vertex 4 → K) (hs : slope4 (diamondQ K) f ≠ 0) :
    solve4 (diamondQ K) f = f cqV01 := by
  rw [solve4, div_eq_iff hs, slope4_diamondQ]
  simp only [diamondQ, update_self, update_of_ne (by decide : cqV012 ≠ top4V),
    update_of_ne (by decide : cqV01 ≠ top4V), update_of_ne (by decide : dmV0 ≠ top4V)]
  ring

/-- On an upper face (top entry `0`), `Q⋄` is `-u₀₁` times its slope. -/
theorem diamondQ_upper4 (a : Cube.InitialData 4 K) (i : Fin 5) :
    diamondQ K (upper4 (diamondQ K) a i) =
      -upper4 (diamondQ K) a i cqV01 * slope4 (diamondQ K) (upper4 (diamondQ K) a i) := by
  have h0 : upper4 (diamondQ K) a i top4V = 0 := by
    simp only [upper4, insertNth_true_top4, ext1_top5]
  rw [slope4_diamondQ, diamondQ, h0]
  ring

/-- Lower-face entries off the top are initial values. -/
private theorem lower4_apply_of_ne (a : Cube.InitialData 4 K) (j : Fin 5) {v : Cube.Vertex 4}
    (hv : v ≠ top4V) : lower4 a j v = a ⟨_, lower4_of_ne_top j hv⟩ := by
  simp [lower4, ext0, lower4_of_ne_top j hv]

/-- The upper entry `{0, 1, 2}` of faces `0 … 3` is the lower solve of face `4`, i.e. `a₀₁`. -/
private theorem upper4_cqV012 (a : Cube.InitialData 4 K)
    (hlow : slope4 (diamondQ K) (lower4 a 4) ≠ 0) (i : Fin 5) (hi : i ≠ 4) :
    upper4 (diamondQ K) a i cqV012 =
      a ⟨Fin.insertNth 4 false cqV01, lower4_of_ne_top 4 (by decide)⟩ := by
  have e : (Fin.insertNth i true cqV012 : Cube.Vertex 5) = Fin.insertNth 4 false top4V := by
    revert i; decide
  rw [upper4, e, ext1_lowerTop, lowerVal4, solve4_diamondQ _ hlow,
    lower4_apply_of_ne a 4 (by decide)]

/-- Integer labels of the diamond packet. -/
private def dmCode (x : Cube.Vertex 5) : ℕ :=
  if x = ![false, true, false, false, false] then 1
  else if x = ![true, false, true, false, false] then 1
  else if x = ![true, false, false, true, false] then 1
  else if x = ![true, true, true, false, false] then 1
  else if x = ![true, false, true, true, false] then 1
  else if x = ![true, true, false, true, false] then 2
  else 0

/-- **`Q⋄` is not consistent**: over a field of characteristic zero, `¬ Consistent5 Q⋄`
(witness: the cross `C₄(2, 3)` is nonzero at an explicit packet with nonzero lower slopes).
Scope: one reducible example; not a classification. -/
theorem not_consistent5_diamondQ [CharZero K] : ¬ Consistent5 (diamondQ K) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hQ := multiAffine4_diamondQ (K := K)
  let a : Cube.InitialData 4 K := fun v ↦ (dmCode v.val : K)
  have hlow : ∀ j, slope4 (diamondQ K) (lower4 a j) ≠ 0 := by
    intro j
    rw [slope4_diamondQ, lower4_apply_of_ne a j (by decide),
      lower4_apply_of_ne a j (by decide), sub_ne_zero]
    exact Nat.cast_injective.ne (by revert j; decide)
  refine not_consistent5_of_cross4_eval_ne_zero hQ a 2 3 ?_
  rw [crossPoly4, map_sub, map_mul, map_mul, eval_upperB4 hQ a hlow, eval_upperB4 hQ a hlow,
    eval_upperA4 hQ a hlow, eval_upperA4 hQ a hlow, diamondQ_upper4, diamondQ_upper4,
    slope4_diamondQ, slope4_diamondQ, upper4_cqV012 a (hlow 4) 2 (by decide),
    upper4_cqV012 a (hlow 4) 3 (by decide)]
  have hs2 := upperScale4_ne_zero hQ a hlow 2
  have hs3 := upperScale4_ne_zero hQ a hlow 3
  have v1 : upper4 (diamondQ K) a 2 cqV01 = (dmCode ![true, true, true, false, false] : K) :=
    ext1_of_lt _ a ⟨_, by decide⟩
  have v2 : upper4 (diamondQ K) a 3 cqV01 = (dmCode ![true, true, false, true, false] : K) :=
    ext1_of_lt _ a ⟨_, by decide⟩
  have v3 : upper4 (diamondQ K) a 2 dmV0 = (dmCode ![true, false, true, false, false] : K) :=
    ext1_of_lt _ a ⟨_, by decide⟩
  have v4 : upper4 (diamondQ K) a 3 dmV0 = (dmCode ![true, false, false, true, false] : K) :=
    ext1_of_lt _ a ⟨_, by decide⟩
  have v5 : a ⟨Fin.insertNth 4 false cqV01, lower4_of_ne_top 4 (by decide)⟩ =
      (dmCode ![true, true, false, false, false] : K) := by
    show (dmCode (Fin.insertNth 4 false cqV01) : K) = _
    congr 2
    decide
  rw [v1, v2, v3, v4, v5]
  have c1 : dmCode ![true, true, true, false, false] = 1 := by decide
  have c2 : dmCode ![true, true, false, true, false] = 2 := by decide
  have c3 : dmCode ![true, false, true, false, false] = 1 := by decide
  have c4 : dmCode ![true, false, false, true, false] = 1 := by decide
  have c5 : dmCode ![true, true, false, false, false] = 0 := by decide
  rw [c1, c2, c3, c4, c5]
  push_cast
  intro h
  apply mul_ne_zero hs2 hs3
  linear_combination h

/-! ## Project-local Mathlib supplement — diamond close-out -/

/-- The diamond packet with parameter `s`: `a₁ = a₀₂ = a₀₃ = a₀₁₂ = a₀₂₃ = 1`, `a₀₁₃ = s`, all
other entries `0` (`dmCode` is the case `s = 2`). -/
private def dmPacket (s : K) : Cube.InitialData 4 K := fun v ↦
  if v.val = ![true, true, false, true, false] then s
  else if v.val = ![false, true, false, false, false] ∨ v.val = ![true, false, true, false, false] ∨
    v.val = ![true, false, false, true, false] ∨ v.val = ![true, true, true, false, false] ∨
    v.val = ![true, false, true, true, false] then 1
  else 0

/-- The lower slopes of `Q⋄` at the diamond packet are `(1, -1, -s, -1, -1)`. -/
private theorem dmPacket_lowerSlope {s : K} (hs0 : s ≠ 0) (j : Fin 5) :
    slope4 (diamondQ K) (lower4 (dmPacket s) j) ≠ 0 := by
  rw [slope4_diamondQ, lower4_apply_of_ne _ j (by decide), lower4_apply_of_ne _ j (by decide)]
  fin_cases j <;> simp (config := {decide := true}) [dmPacket, hs0]

/-- **The upper face `2` of `Q⋄` is not void** (any field): `A'_2 ≠ 0`. -/
theorem upperA4_diamondQ_two_ne_zero : upperA4 (diamondQ K) 2 ≠ 0 := by
  have hQ := multiAffine4_diamondQ (K := K)
  have hl := dmPacket_lowerSlope (K := K) one_ne_zero
  intro h
  have he := eval_upperA4 hQ (dmPacket 1) hl 2
  rw [h, map_zero, slope4_diamondQ, upper4_cqV012 _ (hl 4) 2 (by decide),
    show upper4 (diamondQ K) (dmPacket 1) 2 dmV0 =
      dmPacket 1 ⟨Fin.insertNth 2 true dmV0, by decide⟩ from ext1_of_lt _ _ ⟨_, by decide⟩] at he
  have hv : dmPacket (1 : K) ⟨Fin.insertNth 2 true dmV0, by decide⟩ -
      dmPacket 1 ⟨Fin.insertNth 4 false cqV01, lower4_of_ne_top 4 (by decide)⟩ = 1 := by
    simp (config := {decide := true}) [dmPacket]
  rw [hv, mul_one] at he
  exact upperScale4_ne_zero hQ _ hl 2 he.symm

/-- **`Q⋄` is not consistent, parametric witness** (infinite field): for `s ∉ {0, 1}` the cross
`C₄(2, 3)` is `U₂ U₃ (s - 1) ≠ 0` at the diamond packet with `a₀₁₃ = s`. -/
theorem not_consistent5_diamondQ_of_ne [Infinite K] {s : K} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ¬ Consistent5 (diamondQ K) := by
  have hQ := multiAffine4_diamondQ (K := K)
  have hlow := dmPacket_lowerSlope (K := K) hs0
  refine not_consistent5_of_cross4_eval_ne_zero hQ (dmPacket s) 2 3 ?_
  rw [crossPoly4, map_sub, map_mul, map_mul, eval_upperB4 hQ _ hlow, eval_upperB4 hQ _ hlow,
    eval_upperA4 hQ _ hlow, eval_upperA4 hQ _ hlow, diamondQ_upper4, diamondQ_upper4,
    slope4_diamondQ, slope4_diamondQ, upper4_cqV012 _ (hlow 4) 2 (by decide),
    upper4_cqV012 _ (hlow 4) 3 (by decide)]
  have hs2 := upperScale4_ne_zero hQ _ hlow 2
  have hs3 := upperScale4_ne_zero hQ _ hlow 3
  have v1 : upper4 (diamondQ K) (dmPacket s) 2 cqV01 = 1 := by
    rw [show upper4 (diamondQ K) (dmPacket s) 2 cqV01 =
      dmPacket s ⟨Fin.insertNth 2 true cqV01, by decide⟩ from ext1_of_lt _ _ ⟨_, by decide⟩]
    simp (config := {decide := true}) [dmPacket]
  have v2 : upper4 (diamondQ K) (dmPacket s) 3 cqV01 = s := by
    rw [show upper4 (diamondQ K) (dmPacket s) 3 cqV01 =
      dmPacket s ⟨Fin.insertNth 3 true cqV01, by decide⟩ from ext1_of_lt _ _ ⟨_, by decide⟩]
    simp (config := {decide := true}) [dmPacket]
  have v3 : upper4 (diamondQ K) (dmPacket s) 2 dmV0 = 1 := by
    rw [show upper4 (diamondQ K) (dmPacket s) 2 dmV0 =
      dmPacket s ⟨Fin.insertNth 2 true dmV0, by decide⟩ from ext1_of_lt _ _ ⟨_, by decide⟩]
    simp (config := {decide := true}) [dmPacket]
  have v4 : upper4 (diamondQ K) (dmPacket s) 3 dmV0 = 1 := by
    rw [show upper4 (diamondQ K) (dmPacket s) 3 dmV0 =
      dmPacket s ⟨Fin.insertNth 3 true dmV0, by decide⟩ from ext1_of_lt _ _ ⟨_, by decide⟩]
    simp (config := {decide := true}) [dmPacket]
  have v5 : dmPacket s ⟨Fin.insertNth 4 false cqV01, lower4_of_ne_top 4 (by decide)⟩ = 0 := by
    simp (config := {decide := true}) [dmPacket]
  rw [v1, v2, v3, v4, v5]
  intro h
  apply mul_ne_zero (mul_ne_zero hs2 hs3) (sub_ne_zero.mpr hs1)
  linear_combination h

/-- **`Q⋄` is not consistent over any infinite field** (no characteristic hypothesis). -/
theorem not_consistent5_diamondQ_infinite [Infinite K] : ¬ Consistent5 (diamondQ K) := by
  classical
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  exact not_consistent5_diamondQ_of_ne (s := s) (fun h ↦ hs (by simp [h]))
    (fun h ↦ hs (by simp [h]))

/-- The lower slope product of `Q⋄` is a nonzero polynomial (infinite field). -/
private theorem diamondQ_lowerProd_ne_zero [Infinite K] : ∏ j, lowerA4 (diamondQ K) j ≠ 0 := by
  rw [← CubeType.exists_eval_ne_zero_iff]
  refine ⟨dmPacket 1, ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff]
  intro j _
  rw [eval_lowerA4 multiAffine4_diamondQ]
  exact dmPacket_lowerSlope one_ne_zero j

/-- On the nonzero locus of the lower slopes, `A'_0` and `B'_0` of `Q⋄` vanish. -/
private theorem diamondQ_upper0_eval (a : Cube.InitialData 4 K)
    (ha : eval a (∏ j, lowerA4 (diamondQ K) j) ≠ 0) :
    eval a (upperA4 (diamondQ K) 0) = 0 ∧ eval a (upperB4 (diamondQ K) 0) = 0 := by
  have hQ := multiAffine4_diamondQ (K := K)
  rw [map_prod, Finset.prod_ne_zero_iff] at ha
  have hl : ∀ j, slope4 (diamondQ K) (lower4 a j) ≠ 0 := fun j ↦ by
    rw [← eval_lowerA4 hQ]
    exact ha j (Finset.mem_univ _)
  have hs : slope4 (diamondQ K) (upper4 (diamondQ K) a 0) = 0 := by
    rw [slope4_diamondQ, upper4_cqV012 a (hl 4) 0 (by decide), sub_eq_zero]
    have hw : Cube.weight (Fin.insertNth 0 true dmV0 : Cube.Vertex 5) < 4 := by decide
    rw [show upper4 (diamondQ K) a 0 dmV0 = a ⟨_, hw⟩ from ext1_of_lt _ a ⟨_, hw⟩]
    exact congrArg a (Subtype.ext
      (show (Fin.insertNth 0 true dmV0 : Cube.Vertex 5) = Fin.insertNth 4 false cqV01 by
        decide))
  rw [eval_upperA4 hQ a hl, eval_upperB4 hQ a hl, diamondQ_upper4, hs]
  simp

/-- **The upper face `0` of `Q⋄` is void, slope part** (infinite field): `A'_0 = 0`. -/
theorem upperA4_diamondQ_zero [Infinite K] : upperA4 (diamondQ K) 0 = 0 :=
  CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus diamondQ_lowerProd_ne_zero
    fun a ha ↦ (diamondQ_upper0_eval a ha).1

/-- **The upper face `0` of `Q⋄` is void, constant part** (infinite field): `B'_0 = 0`. -/
theorem upperB4_diamondQ_zero [Infinite K] : upperB4 (diamondQ K) 0 = 0 :=
  CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus diamondQ_lowerProd_ne_zero
    fun a ha ↦ (diamondQ_upper0_eval a ha).2

/-- **The fixed pivot `0` sees nothing for `Q⋄`**: over an infinite field `C₄(i, 0) = 0` for all
`i` (indeed `A'_0 = B'_0 = 0`), although `Q⋄` is not consistent (characteristic zero). So in
`consistent5_iff_lower_and_pivot` the pivot must have `A'_k ≠ 0`. -/
theorem crossPoly4_diamondQ_zero [Infinite K] (i : Fin 5) : crossPoly4 (diamondQ K) i 0 = 0 := by
  rw [crossPoly4, upperA4_diamondQ_zero, upperB4_diamondQ_zero]
  ring

end IntegrableSystems.BHCC
