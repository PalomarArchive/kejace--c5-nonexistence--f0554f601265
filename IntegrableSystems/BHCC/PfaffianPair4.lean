module

public import IntegrableSystems.BHCC.Certificates4Converse
public import IntegrableSystems.BHCC.Spec
public import IntegrableSystems.Classification.OppositeVertex4

/-!
# The quadratic Pfaffian pair fails the 5-cube test

For `c : K` the Pfaffian pair is the opposite-pair residual
`Q_c = ττ₁₂₃₄ - τ₁₂τ₃₄ + τ₁₃τ₂₄ - τ₁₄τ₂₃ - c (τ₁τ₂₃₄ - τ₂τ₁₃₄ + τ₃τ₁₂₄ - τ₄τ₁₂₃)`
(`OppositeVertex4.residual ![1, -c, c, -1, -c, 1, -1, c]`).

* `pfaffianPair4`, `pfaffianPairPoly4`, `polyFn_pfaffianPairPoly4`, `multiAffine4_pfaffianPair4`:
  the family, its polynomial form, and multiaffinity;
* `pfaffianPair4_packet`: over every field and for every `c`, the sparse datum
  `OppositeVertex4.sparseData 7 25` is forward-regular, with tops `(1, 0, 0, 0, 0)`;
* `not_genericAgree4_of_regular_disagree`, `not_consistent5_of_regular_disagree4`: over an
  infinite field, one forward-regular disagreeing datum excludes `GenericAgree4` and
  `Consistent5` of a multiaffine `Q` (the regular datum supplies `G₄ ≠ 0`);
* `not_genericAgree4_pfaffianPair4`, `not_consistent5_pfaffianPair4`,
  `not_isBHCCPoly_pfaffianPair4`: over an infinite field the family fails for every `c`;
* `irreducible_pfaffianPairPoly4`, `absIrreducible_pfaffianPairPoly4`: over every field the
  polynomial is (absolutely) irreducible, so the failure is not a reducibility artefact.

Scope: a bounded exclusion of one named one-parameter family. It is not the parity-wise
invariant lead `I(even) = c I(odd)` in general, and no E1 claim is made.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## The family -/

/-- **The Pfaffian pair** `Q_c`: the even Pfaffian `ττ₁₂₃₄ - τ₁₂τ₃₄ + τ₁₃τ₂₄ - τ₁₄τ₂₃` minus `c`
times the odd one, as an opposite-pair residual. -/
def pfaffianPair4 (c : K) : (Cube.Vertex 4 → K) → K :=
  OppositeVertex4.residual ![1, -c, c, -1, -c, 1, -1, c]

/-- The polynomial form of the Pfaffian pair in the sixteen vertex variables. -/
noncomputable def pfaffianPairPoly4 (c : K) : MvPolynomial (Cube.Vertex 4) K :=
  X (OppositeVertex4.vertex 0) * X (OppositeVertex4.vertex 15) -
    C c * (X (OppositeVertex4.vertex 1) * X (OppositeVertex4.vertex 14)) +
    C c * (X (OppositeVertex4.vertex 2) * X (OppositeVertex4.vertex 13)) -
    X (OppositeVertex4.vertex 3) * X (OppositeVertex4.vertex 12) -
    C c * (X (OppositeVertex4.vertex 4) * X (OppositeVertex4.vertex 11)) +
    X (OppositeVertex4.vertex 5) * X (OppositeVertex4.vertex 10) -
    X (OppositeVertex4.vertex 6) * X (OppositeVertex4.vertex 9) +
    C c * (X (OppositeVertex4.vertex 7) * X (OppositeVertex4.vertex 8))

/-- The polynomial form evaluates to the Pfaffian pair. -/
theorem polyFn_pfaffianPairPoly4 (c : K) : polyFn (pfaffianPairPoly4 c) = pfaffianPair4 c := by
  funext f
  simp only [polyFn, pfaffianPairPoly4, pfaffianPair4, OppositeVertex4.residual, map_add, map_sub,
    map_mul, eval_X, eval_C]
  simp
  ring

set_option maxRecDepth 5000 in
/-- Binary labels below `16` name distinct vertices of the 4-cube (label facts by `decide`). -/
theorem vertex4_eq (m n : ℕ) (hm : m < 16) (hn : n < 16) :
    OppositeVertex4.vertex (n := 4) m = OppositeVertex4.vertex n ↔ m = n := by
  have h : ∀ a b : Fin 16, OppositeVertex4.vertex (n := 4) a.val = OppositeVertex4.vertex b.val ↔
      a.val = b.val := by decide
  exact h ⟨m, hm⟩ ⟨n, hn⟩

/-- Every vertex of the 4-cube is a binary label below `16`. -/
theorem exists_vertex4 (v : Cube.Vertex 4) : ∃ m : Fin 16, v = OppositeVertex4.vertex m.val := by
  revert v; decide

/-- The Pfaffian pair is multiaffine: every vertex occurs in exactly one product, once. -/
theorem multiAffine4_pfaffianPair4 (c : K) : MultiAffine4 (pfaffianPair4 c) := by
  intro f v y
  obtain ⟨m, rfl⟩ := exists_vertex4 v
  simp only [pfaffianPair4, OppositeVertex4.residual, update_apply]
  fin_cases m <;> simp [vertex4_eq] <;> ring

/-! ## The sparse packet -/

/-- The part of `Q_c` free of the top value `τ₁₂₃₄`. -/
def pfaffianRest4 (c : K) (f : Cube.Vertex 4 → K) : K :=
  -c * f (OppositeVertex4.vertex 1) * f (OppositeVertex4.vertex 14) +
    c * f (OppositeVertex4.vertex 2) * f (OppositeVertex4.vertex 13) -
    f (OppositeVertex4.vertex 3) * f (OppositeVertex4.vertex 12) -
    c * f (OppositeVertex4.vertex 4) * f (OppositeVertex4.vertex 11) +
    f (OppositeVertex4.vertex 5) * f (OppositeVertex4.vertex 10) -
    f (OppositeVertex4.vertex 6) * f (OppositeVertex4.vertex 9) +
    c * f (OppositeVertex4.vertex 7) * f (OppositeVertex4.vertex 8)

/-- The all-true vertex of the 4-cube has label `15`. -/
theorem top4V_eq_vertex : top4V = OppositeVertex4.vertex (n := 4) 15 := by decide

/-- `Q_c` is `τ · τ₁₂₃₄ + (rest)` in its top argument. -/
theorem pfaffianPair4_update_top (c : K) (f : Cube.Vertex 4 → K) (y : K) :
    pfaffianPair4 c (update f top4V y) = f (OppositeVertex4.vertex 0) * y + pfaffianRest4 c f := by
  rw [top4V_eq_vertex]
  simp only [pfaffianPair4, OppositeVertex4.residual, pfaffianRest4, update_apply]
  simp [vertex4_eq]
  ring

/-- The top slope of `Q_c` is the base value `τ`. -/
theorem slope4_pfaffianPair4 (c : K) (f : Cube.Vertex 4 → K) :
    slope4 (pfaffianPair4 c) f = f (OppositeVertex4.vertex 0) := by
  rw [slope4, pfaffianPair4_update_top, pfaffianPair4_update_top]
  ring

/-- The solved top of `Q_c` is `-(rest) / τ`. -/
theorem solve4_pfaffianPair4 (c : K) (f : Cube.Vertex 4 → K) :
    solve4 (pfaffianPair4 c) f = -pfaffianRest4 c f / f (OppositeVertex4.vertex 0) := by
  rw [solve4, slope4_pfaffianPair4, pfaffianPair4_update_top]
  ring_nf

/-- The sparse datum: base and singletons `1`, `τ₁₂₃ = τ₁₄₅ = 1`, all other initial values `0`. -/
local notation "𝔞" => OppositeVertex4.sparseData (K := K) 7 25

/-- Every lower face of the sparse datum has base value `1`. -/
theorem lower4_sparse_base (j : Fin 5) : lower4 𝔞 j (OppositeVertex4.vertex 0) = 1 := by
  fin_cases j <;> norm_num [lower4, ext0, OppositeVertex4.insert_vertex,
    OppositeVertex4.insertedIndex, OppositeVertex4.sparseData, OppositeVertex4.weight_vertex5,
    OppositeVertex4.weightLabel, OppositeVertex4.vertex5_eq]

/-- The five lower solves of `Q_c` at the sparse datum are `(0, -c, -c, -c, -c)`. -/
theorem lowerVal4_pfaffianPair4_sparse (c : K) (j : Fin 5) :
    lowerVal4 (pfaffianPair4 c) 𝔞 j = ![0, -c, -c, -c, -c] j := by
  rw [lowerVal4, solve4_pfaffianPair4, lower4_sparse_base]
  fin_cases j <;> norm_num [pfaffianRest4, lower4, ext0, OppositeVertex4.insert_vertex,
    OppositeVertex4.insertedIndex, OppositeVertex4.sparseData, OppositeVertex4.weight_vertex5,
    OppositeVertex4.weightLabel, OppositeVertex4.vertex5_eq]
  all_goals norm_num [OppositeVertex4.vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq]

/-- Missing coordinates of the five weight-four vertices of the 5-cube, by label. -/
theorem missCoord_vertex15 : missCoord (OppositeVertex4.vertex 15) = 4 := by decide
theorem missCoord_vertex23 : missCoord (OppositeVertex4.vertex 23) = 3 := by decide
theorem missCoord_vertex27 : missCoord (OppositeVertex4.vertex 27) = 2 := by decide
theorem missCoord_vertex29 : missCoord (OppositeVertex4.vertex 29) = 1 := by decide
theorem missCoord_vertex30 : missCoord (OppositeVertex4.vertex 30) = 0 := by decide

/-- Every upper face of the sparse datum has base value `1` (a singleton of the 5-cube). -/
theorem upper4_sparse_base (c : K) (i : Fin 5) :
    upper4 (pfaffianPair4 c) 𝔞 i (OppositeVertex4.vertex 0) = 1 := by
  fin_cases i <;> norm_num [upper4, ext1, OppositeVertex4.insert_vertex,
    OppositeVertex4.insertedIndex, OppositeVertex4.sparseData, OppositeVertex4.weight_vertex5,
    OppositeVertex4.weightLabel, OppositeVertex4.vertex5_eq]

/-- The five tops of `Q_c` at the sparse datum are `(1, 0, 0, 0, 0)`. -/
theorem top4_pfaffianPair4_sparse (c : K) (i : Fin 5) :
    top4 (pfaffianPair4 c) 𝔞 i = ![1, 0, 0, 0, 0] i := by
  rw [top4, solve4_pfaffianPair4, upper4_sparse_base]
  fin_cases i <;> norm_num [pfaffianRest4, upper4, ext1, OppositeVertex4.insert_vertex,
    OppositeVertex4.insertedIndex, OppositeVertex4.sparseData, OppositeVertex4.weight_vertex5,
    OppositeVertex4.weightLabel, OppositeVertex4.vertex5_eq, missCoord_vertex15,
    missCoord_vertex23, missCoord_vertex27, missCoord_vertex29, missCoord_vertex30,
    lowerVal4_pfaffianPair4_sparse]
  all_goals norm_num [OppositeVertex4.vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq]

/-- **The sparse packet**: over every field and for every `c`, the datum `sparseData 7 25` is
forward-regular for `Q_c` (all ten slopes `1`), with top `1` from face `0` and `0` from the
other four faces. -/
theorem pfaffianPair4_packet (c : K) :
    ForwardRegular4 (pfaffianPair4 c) 𝔞 ∧ top4 (pfaffianPair4 c) 𝔞 0 = 1 ∧
      ∀ i, i ≠ 0 → top4 (pfaffianPair4 c) 𝔞 i = 0 := by
  refine ⟨⟨fun j ↦ ?_, fun i ↦ ?_⟩, by simp [top4_pfaffianPair4_sparse], fun i hi ↦ ?_⟩
  · rw [slope4_pfaffianPair4, lower4_sparse_base]; exact one_ne_zero
  · rw [slope4_pfaffianPair4, upper4_sparse_base]; exact one_ne_zero
  · rw [top4_pfaffianPair4_sparse]
    fin_cases i <;> simp_all

/-! ## The bridge and the exclusion -/

/-- **One regular disagreeing datum excludes generic agreement**: over an infinite field, a
multiaffine `Q` with a forward-regular datum whose five tops do not agree is not
`GenericAgree4`. -/
theorem not_genericAgree4_of_regular_disagree [Infinite K] {Q : (Cube.Vertex 4 → K) → K}
    (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K} (hreg : ForwardRegular4 Q a)
    (hdis : ¬ Agree4 Q a) : ¬ GenericAgree4 Q := by
  intro h
  have ha := (eval_regPoly4_ne_zero_iff hQ a).mpr hreg
  exact hdis ((agree4_iff_cross_eval hQ ha).mpr fun i ↦ cross4_eval_eq_zero_of_genericAgree4 hQ h a i)

/-- **One regular disagreeing datum excludes 5-cube consistency**: over an infinite field, a
multiaffine `Q` with a forward-regular disagreeing datum is not `Consistent5`. No covariance
hypothesis is needed: the regular datum gives `G₄ ≠ 0`. -/
theorem not_consistent5_of_regular_disagree4 [Infinite K] {Q : (Cube.Vertex 4 → K) → K}
    (hQ : MultiAffine4 Q) {a : Cube.InitialData 4 K} (hreg : ForwardRegular4 Q a)
    (hdis : ¬ Agree4 Q a) : ¬ Consistent5 Q := by
  intro hc
  have ha := (eval_regPoly4_ne_zero_iff hQ a).mpr hreg
  refine not_genericAgree4_of_regular_disagree hQ hreg hdis
    (genericAgree4_of_consistent5_of_regPoly4_ne_zero hQ hc fun h ↦ ha ?_)
  rw [h, map_zero]

/-- The tops of `Q_c` at the sparse datum disagree. -/
theorem not_agree4_pfaffianPair4_sparse (c : K) : ¬ Agree4 (pfaffianPair4 c) 𝔞 := by
  intro h
  have h1 := h 1
  obtain ⟨-, h0, hi⟩ := pfaffianPair4_packet c
  rw [h0, hi 1 (by decide)] at h1
  exact zero_ne_one h1

/-- **The Pfaffian pair is not generically agreeing**, for every `c` over an infinite field. -/
theorem not_genericAgree4_pfaffianPair4 [Infinite K] (c : K) :
    ¬ GenericAgree4 (pfaffianPair4 c) :=
  not_genericAgree4_of_regular_disagree (multiAffine4_pfaffianPair4 c)
    (pfaffianPair4_packet c).1 (not_agree4_pfaffianPair4_sparse c)

/-- **The Pfaffian pair is not consistent on the 5-cube**, for every `c` over an infinite
field. Scope: this one-parameter family only. -/
theorem not_consistent5_pfaffianPair4 [Infinite K] (c : K) :
    ¬ Consistent5 (pfaffianPair4 c) :=
  not_consistent5_of_regular_disagree4 (multiAffine4_pfaffianPair4 c)
    (pfaffianPair4_packet c).1 (not_agree4_pfaffianPair4_sparse c)

/-- **The Pfaffian pair fails the repaired specification**, for every `c` over an infinite
field (it fails the consistency clause). -/
theorem not_isBHCCPoly_pfaffianPair4 [Infinite K] (c : K) :
    ¬ IsBHCCPoly (pfaffianPairPoly4 c) := by
  rintro ⟨-, A, -, hc, -⟩
  rw [polyFn_pfaffianPairPoly4] at hc
  exact not_consistent5_pfaffianPair4 c hc

/-! ## Irreducibility -/

private theorem aeval_update_eq_self {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {k : σ}
    (hP : k ∉ P.vars) (c : MvPolynomial σ K) :
    aeval (update (X : σ → MvPolynomial σ K) k c) P = P := by
  conv_rhs => rw [← aeval_X_left_apply P]
  rw [aeval_def, aeval_def]
  refine eval₂_congr _ _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ k := by
    rintro rfl
    exact hP ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

private theorem eval_update_eq_self {σ : Type*} [DecidableEq σ] {P : MvPolynomial σ K} {k : σ}
    (hk : k ∉ P.vars) (y : σ → K) (t : K) : eval (update y k t) P = eval y P := by
  refine MvPolynomial.eval₂_congr (p := P) (f := RingHom.id K) _ _ fun {i} {d} hi hd ↦ ?_
  have : i ≠ k := by
    rintro rfl
    exact hk ((mem_vars_iff_mem_support _).mpr ⟨d, mem_support_iff.mpr hd, hi⟩)
  rw [update_of_ne this]

/-- The top slope of `pfaffianPairPoly4 c` in `X₁₂₃₄` is `X_∅`. -/
private theorem slope_pfaffianPairPoly4 (c : K) :
    aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
        (OppositeVertex4.vertex 15) 1) (pfaffianPairPoly4 c) -
      aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
        (OppositeVertex4.vertex 15) 0) (pfaffianPairPoly4 c) = X (OppositeVertex4.vertex 0) := by
  simp [pfaffianPairPoly4, vertex4_eq]

/-- `pfaffianPairPoly4 c` has degree at most one in `X₁₂₃₄`. -/
private theorem degreeOf_pfaffianPairPoly4_le (c : K) :
    (pfaffianPairPoly4 c).degreeOf (OppositeVertex4.vertex 15) ≤ 1 := by
  classical
  have hadd {f g : MvPolynomial (Cube.Vertex 4) K} {i : Cube.Vertex 4} (hf : f.degreeOf i ≤ 1)
      (hg : g.degreeOf i ≤ 1) : (f + g).degreeOf i ≤ 1 :=
    (degreeOf_add_le _ _ _).trans (max_le hf hg)
  have hsub {f g : MvPolynomial (Cube.Vertex 4) K} {i : Cube.Vertex 4} (hf : f.degreeOf i ≤ 1)
      (hg : g.degreeOf i ≤ 1) : (f - g).degreeOf i ≤ 1 :=
    (degreeOf_sub_le _ _ _).trans (max_le hf hg)
  have hC {f : MvPolynomial (Cube.Vertex 4) K} {i : Cube.Vertex 4} (a : K) (hf : f.degreeOf i ≤ 1) :
      (C a * f).degreeOf i ≤ 1 :=
    (degreeOf_C_mul_le _ _ _).trans hf
  have hXX (m n : ℕ) (hm : m < 16) (hn : n < 16) (hmn : m ≠ 15 ∨ n ≠ 15) :
      (X (OppositeVertex4.vertex m) * X (OppositeVertex4.vertex n) :
        MvPolynomial (Cube.Vertex 4) K).degreeOf (OppositeVertex4.vertex 15) ≤ 1 := by
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_X, degreeOf_X]
    simp only [vertex4_eq 15 m (by norm_num) hm, vertex4_eq 15 n (by norm_num) hn]
    split_ifs <;> omega
  unfold pfaffianPairPoly4
  repeat (first
    | with_reducible apply hadd
    | with_reducible apply hsub)
  all_goals (try with_reducible refine hC c ?_)
  all_goals exact hXX _ _ (by norm_num) (by norm_num) (by norm_num)

/-- A factor of `pfaffianPairPoly4 c` free of `X₁₂₃₄` is a unit. -/
private theorem isUnit_of_pfaffianPairPoly4_eq_mul (c : K)
    {A B : MvPolynomial (Cube.Vertex 4) K} (hAB : pfaffianPairPoly4 c = A * B)
    (hA : A.degreeOf (OppositeVertex4.vertex 15) = 0) : IsUnit A := by
  classical
  have hA' : OppositeVertex4.vertex 15 ∉ A.vars := fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) hA
  set S := aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
      (OppositeVertex4.vertex 15) 1) B -
    aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
      (OppositeVertex4.vertex 15) 0) B with hS
  have hX : (X (OppositeVertex4.vertex 0) : MvPolynomial (Cube.Vertex 4) K) = A * S := by
    rw [← slope_pfaffianPairPoly4 c, hAB, map_mul, map_mul, aeval_update_eq_self hA',
      aeval_update_eq_self hA', hS]
    ring
  have hB : aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
      (OppositeVertex4.vertex 15) 0) (pfaffianPairPoly4 c) =
      A * aeval (update (X : Cube.Vertex 4 → MvPolynomial (Cube.Vertex 4) K)
        (OppositeVertex4.vertex 15) 0) B := by
    rw [hAB, map_mul, aeval_update_eq_self hA']
  have hX0 : (X (OppositeVertex4.vertex 0) : MvPolynomial (Cube.Vertex 4) K) ≠ 0 := X_ne_zero _
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (hX ▸ hX0)
  have hS0 : S ≠ 0 := right_ne_zero_of_mul (hX ▸ hX0)
  have htd := totalDegree_mul_of_isDomain hA0 hS0
  rw [← hX, totalDegree_X] at htd
  rcases (by omega : A.totalDegree = 0 ∨ S.totalDegree = 0) with h | h
  · rw [totalDegree_eq_zero_iff_eq_C] at h
    have hc : A.coeff 0 ≠ 0 := fun hc ↦ hA0 (by rw [h, hc, C_0])
    rw [h]
    exact (Ne.isUnit hc).map C
  · exfalso
    rw [totalDegree_eq_zero_iff_eq_C] at h
    have hs : S.coeff 0 ≠ 0 := fun hc ↦ hS0 (by rw [h, hc, C_0])
    let x : Cube.Vertex 4 → K := fun v ↦
      if v = OppositeVertex4.vertex 3 ∨ v = OppositeVertex4.vertex 12 then 1 else 0
    have e1 := congrArg (MvPolynomial.eval x) hX
    rw [h, map_mul, eval_C, eval_X] at e1
    have hx0 : x (OppositeVertex4.vertex 0) = 0 := by simp [x, vertex4_eq]
    have hAx : eval x A = 0 := by
      rw [hx0] at e1
      exact (mul_eq_zero.mp e1.symm).resolve_right hs
    have e2 := congrArg (MvPolynomial.eval x) hB
    rw [map_mul, hAx, zero_mul] at e2
    simp [x, pfaffianPairPoly4, vertex4_eq] at e2

/-- **Irreducibility**: over every field and for every `c`, `pfaffianPairPoly4 c` is
irreducible. -/
theorem irreducible_pfaffianPairPoly4 (c : K) : Irreducible (pfaffianPairPoly4 c) := by
  classical
  have hT : OppositeVertex4.vertex 15 ∈ (pfaffianPairPoly4 c).vars := by
    by_contra h
    have := eval_update_eq_self h
      (fun v ↦ if v = OppositeVertex4.vertex 0 then (1 : K) else 0) 1
    simp [pfaffianPairPoly4, vertex4_eq] at this
  have hP0 : pfaffianPairPoly4 c ≠ 0 := fun h ↦ by simp [h] at hT
  have hdeg := degreeOf_pfaffianPairPoly4_le c
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hu.exists_right_inv
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    have := degreeOf_mul_eq (n := OppositeVertex4.vertex 15) hP0 hu0
    rw [hu, degreeOf_one] at this
    exact (mem_vars_iff_degreeOf_ne_zero.mp hT) (by omega)
  · have ha : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hP0)
    have hb : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hP0)
    have hd := degreeOf_mul_eq (n := OppositeVertex4.vertex 15) ha hb
    rw [← hab] at hd
    rcases (by omega : a.degreeOf (OppositeVertex4.vertex 15) = 0 ∨
        b.degreeOf (OppositeVertex4.vertex 15) = 0) with h | h
    · exact Or.inl (isUnit_of_pfaffianPairPoly4_eq_mul c hab h)
    · exact Or.inr (isUnit_of_pfaffianPairPoly4_eq_mul c (hab.trans (mul_comm a b)) h)

/-- **Absolute irreducibility**: over every field and for every `c`, `pfaffianPairPoly4 c` is
absolutely irreducible (its base change is the same family over `AlgebraicClosure K`). -/
theorem absIrreducible_pfaffianPairPoly4 (c : K) : AbsIrreducible (pfaffianPairPoly4 c) := by
  have h : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (pfaffianPairPoly4 c) =
      pfaffianPairPoly4 (algebraMap K (AlgebraicClosure K) c) := by
    simp [pfaffianPairPoly4]
  rw [AbsIrreducible, h]
  exact irreducible_pfaffianPairPoly4 _

end IntegrableSystems.BHCC
