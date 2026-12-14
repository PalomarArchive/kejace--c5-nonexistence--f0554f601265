module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.S1NVIndet

/-!
# The `c₀` lemma on a common factor of a lower face (`LeafBetaGraph`, O1 lane BETA)

`indet_elim_pointwise` (module `S1NVIndet`) is the `c₀` lemma at a single point where lower face
`j₀` is degenerate. This module gives the forms that a non-coordinate locus needs. Let `φ` be a
coordinate map of the initial data (for example a collapse, or the identity) and let `q` be an
irreducible polynomial in the coordinates of the family, of degree one in some variable, that
divides both `rename φ (lowerA4 (polyFn P) j₀)` and `rename φ (lowerB4 (polyFn P) j₀)`. Lower face
`j₀` is then degenerate on the hypersurface `q = 0` of the family. All statements are
divisibilities by `q` between cleared polynomials, so no value of a variable is substituted and no
lower slope has to be nonzero.

* `eval_eq_zero_of_lowerRel`: the divisibility argument of `indet_elim_pointwise` for an arbitrary
  polynomial `G` in place of `crossSubst4`.
* `indet_elim_pointwise_pair`: if `B_{j₀}(a) + c₀ A_{j₀}(a) = 0`, the cross polynomial of two
  upper faces `i, i' ≠ j₀`, both with `Z_{j₀} := c₀`, vanishes at `a`. Upper face `j₀` is not
  involved.
* `dvd_rename_crossSubst4_of_dvd_lowerAB`, `dvd_rename_crossSubstPair4_of_dvd_lowerAB`: `q` divides
  the substituted cross polynomials on the family, for every `c₀`.
* `dvd_rename_upperTwoPoint4_or_dvd_upper`: `q` divides the two-point Wronskian of upper `i` in the
  slot of `Z_{j₀}`, or `q` divides both cleared polynomials of upper `j₀`.
* `eval_upperTwoPoint4_of_lowerA4_ne_zero`: where the lower slopes are nonzero, the two-point
  Wronskian is the product of the squared slopes and the `2 × 2` minor of `(topBSub P, topASub P)`
  at the two upper-`i` profiles.

None of these statements assumes Stratum 5c.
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

noncomputable section

section LeafBetaGraph

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

/-- Cross polynomial of the upper faces `i` and `i'`, both with the slot of `Z_{j₀}` set to `c₀`. -/
def crossSubstPair4 (Q : (Vertex 4 → K) → K) (j₀ : Fin 5) (c₀ : K) (i i' : Fin 5) : 𝓡 :=
  upperB4Subst Q j₀ c₀ i * upperA4Subst Q j₀ c₀ i' -
    upperB4Subst Q j₀ c₀ i' * upperA4Subst Q j₀ c₀ i

/-- Two-point Wronskian of upper face `i` in the slot of `Z_{j₀}`, at the slot values `c`, `c'`. -/
def upperTwoPoint4 (Q : (Vertex 4 → K) → K) (j₀ : Fin 5) (c c' : K) (i : Fin 5) : 𝓡 :=
  upperB4Subst Q j₀ c i * upperA4Subst Q j₀ c' i -
    upperB4Subst Q j₀ c' i * upperA4Subst Q j₀ c i

/-- **Divisibility argument of the `c₀` lemma, for an arbitrary polynomial.** If
`A_{j₀}(b) · G(b) = 0` at every point `b` with `B_{j₀}(b) + c₀ A_{j₀}(b) = 0`, then `G` vanishes
at every such point, including the points where lower `j₀` is degenerate. -/
theorem eval_eq_zero_of_lowerRel [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (j₀ : Fin 5) (c₀ : K) (G : 𝓡)
    (hG : ∀ b : InitialData 4 K,
      eval b (lowerB4 (polyFn P) j₀) + c₀ * eval b (lowerA4 (polyFn P) j₀) = 0 →
      eval b (lowerA4 (polyFn P) j₀) * eval b G = 0)
    (a : InitialData 4 K)
    (ha : eval a (lowerB4 (polyFn P) j₀) + c₀ * eval a (lowerA4 (polyFn P) j₀) = 0) :
    eval a G = 0 := by
  classical
  obtain ⟨hHne, hHma, hHcop⟩ := coprime_Hc_topASub h.irreducible h.fullSupport h.multiAffine c₀
  set H : MvPolynomial NonTop4 K := topBSub P + C c₀ * topASub P
  set x : NonTop4 → K := fun v ↦ lower4 a j₀ v.1
  have hHx : eval x H = 0 := by
    have hA := eval_rename_lowerInitSub j₀ (topASub P) a
    have hB := eval_rename_lowerInitSub j₀ (topBSub P) a
    rw [← lowerA4_eq_rename_topASub h.multiAffine j₀] at hA
    rw [← lowerB4_eq_rename_topBSub h.multiAffine j₀] at hB
    simp only [H, map_add, map_mul, eval_C]
    rw [← hA, ← hB]; exact ha
  obtain ⟨q, hq_irr, hqH, hqx⟩ := exists_irred_factor_map_eq_zero (MvPolynomial.eval x) hHne hHx
  have hq_not_A : ¬ q ∣ topASub P := fun hqA ↦ hq_irr.not_isUnit (hHcop q hqH hqA)
  have hq_ma (v : NonTop4) : q.degreeOf v ≤ 1 := by
    obtain ⟨u, hu⟩ := hqH
    have hu_ne : u ≠ 0 := right_ne_zero_of_mul (hu ▸ hHne)
    have hmd := degreeOf_mul_eq hq_irr.ne_zero hu_ne (n := v)
    have hle := hHma v
    rw [hu, hmd] at hle; omega
  have hex_v0 : ∃ v₀ : NonTop4, q.degreeOf v₀ = 1 := by
    by_contra hall; push Not at hall
    have hdeg0 : ∀ v : NonTop4, q.degreeOf v = 0 := fun v ↦ by
      have h1 := hq_ma v; have h2 := hall v; omega
    have htot0 : q.totalDegree = 0 := by
      rw [totalDegree]
      refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Nat.zero_le _)
      rw [Finsupp.sum]
      refine le_trans (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _) ?_
      have hz : ∀ v : NonTop4, m v = 0 := fun v ↦ by
        have := (monomial_le_degreeOf v hm).trans (le_of_eq (hdeg0 v)); omega
      simp [hz]
    have hqC : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot0
    have hcne : q.coeff 0 ≠ 0 := fun h0 ↦ hq_irr.ne_zero (by rw [hqC, h0, map_zero])
    exact hq_irr.not_isUnit (by rw [hqC]; exact (IsUnit.mk0 (q.coeff 0) hcne).map C)
  obtain ⟨v₀, hv₀⟩ := hex_v0
  let q₀ : 𝓡 := rename (lowerInitSub j₀) q
  have hq₀_irr : Irreducible q₀ := irreducible_rename_of_injective (lowerInitSub_injective j₀) hq_irr
  have hq₀_deg : q₀.degreeOf (lowerInitSub j₀ v₀) = 1 := by
    rw [degreeOf_rename_of_injective (lowerInitSub_injective j₀), hv₀]
  have hq₀_not_A : ¬ q₀ ∣ lowerA4 (polyFn P) j₀ := by
    rw [lowerA4_eq_rename_topASub h.multiAffine j₀]
    exact not_dvd_rename_of_not_dvd (lowerInitSub_injective j₀)
      (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1 hq_not_A
  have hvan : ∀ b : InitialData 4 K, eval b q₀ = 0 →
      eval b (lowerA4 (polyFn P) j₀ * G) = 0 := by
    intro b hbq
    have hrel : eval b (lowerB4 (polyFn P) j₀) + c₀ * eval b (lowerA4 (polyFn P) j₀) = 0 := by
      rw [lowerA4_eq_rename_topASub h.multiAffine j₀, lowerB4_eq_rename_topBSub h.multiAffine j₀]
      obtain ⟨u, hu⟩ := hqH
      have hrenH : rename (lowerInitSub j₀) H = q₀ * rename (lowerInitSub j₀) u := by
        rw [hu, map_mul]
      have hev := congrArg (MvPolynomial.eval b) hrenH
      simp only [H, map_add, map_mul, rename_C, eval_C, hbq, zero_mul] at hev
      exact hev
    rw [map_mul]
    exact hG b hrel
  have hdvd_prod : q₀ ∣ lowerA4 (polyFn P) j₀ * G :=
    dvd_of_irred_degreeOf_eq_one_of_eval_zero hq₀_irr hq₀_deg hvan
  have hprime : Prime q₀ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq₀_irr
  have hq₀_dvd : q₀ ∣ G := (hprime.dvd_or_dvd hdvd_prod).resolve_left hq₀_not_A
  obtain ⟨R, hR⟩ := hq₀_dvd
  rw [hR, map_mul]
  have hq₀_a : eval a q₀ = 0 := by
    rw [show eval a q₀ = eval x q from eval_rename_lowerInitSub j₀ q a]
    exact hqx
  rw [hq₀_a, zero_mul]

/-- **Pointwise `c₀` lemma for two upper faces.** If `B_{j₀}(a) + c₀ A_{j₀}(a) = 0`, the cross
polynomial of the upper faces `i, i' ≠ j₀`, both with `Z_{j₀} := c₀`, vanishes at `a`. -/
theorem indet_elim_pointwise_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {j₀ i i' : Fin 5} (hi : j₀ ≠ i) (hi' : j₀ ≠ i') (c₀ : K)
    (a : InitialData 4 K)
    (ha : eval a (lowerB4 (polyFn P) j₀) + c₀ * eval a (lowerA4 (polyFn P) j₀) = 0) :
    eval a (crossSubstPair4 (polyFn P) j₀ c₀ i i') = 0 := by
  have hcross : crossPoly4 (polyFn P) i i' = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i i'
  refine eval_eq_zero_of_lowerRel h j₀ c₀ _ (fun b hrel ↦ ?_) a ha
  have hBi := eval_upperB4_eq_mul_subst (polyFn P) hi c₀ b hrel
  have hAi := eval_upperA4_eq_mul_subst (polyFn P) hi c₀ b hrel
  have hBi' := eval_upperB4_eq_mul_subst (polyFn P) hi' c₀ b hrel
  have hAi' := eval_upperA4_eq_mul_subst (polyFn P) hi' c₀ b hrel
  have hc0 : eval b (crossPoly4 (polyFn P) i i') = 0 := by rw [hcross, map_zero]
  simp only [crossPoly4, map_sub, map_mul, hBi, hAi, hBi', hAi'] at hc0
  have hsq : eval b (lowerA4 (polyFn P) j₀) *
      (eval b (lowerA4 (polyFn P) j₀) * eval b (crossSubstPair4 (polyFn P) j₀ c₀ i i')) = 0 := by
    simp only [crossSubstPair4, map_mul, map_sub]
    linear_combination hc0
  rcases mul_eq_zero.mp hsq with h0 | h0
  · rw [h0, zero_mul]
  · exact h0

section Family

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

omit [Fintype τ] [DecidableEq τ] in
/-- A common factor `q` of `(A_{j₀}, B_{j₀})` on the family `φ` makes lower `j₀` degenerate at
every point of the hypersurface `q = 0`. -/
private theorem lowerRel_of_dvd {P : MvPolynomial (Vertex 4) K} (φ : InitialVertex 4 → τ)
    {q : MvPolynomial τ K} {j₀ : Fin 5}
    (hA : q ∣ rename φ (lowerA4 (polyFn P) j₀)) (hB : q ∣ rename φ (lowerB4 (polyFn P) j₀))
    (c₀ : K) (b : τ → K) (hb : eval b q = 0) :
    eval (b ∘ φ) (lowerB4 (polyFn P) j₀) + c₀ * eval (b ∘ φ) (lowerA4 (polyFn P) j₀) = 0 := by
  obtain ⟨rA, hrA⟩ := hA
  obtain ⟨rB, hrB⟩ := hB
  have hA0 : eval (b ∘ φ) (lowerA4 (polyFn P) j₀) = 0 := by
    rw [← eval_rename, hrA, map_mul, hb, zero_mul]
  have hB0 : eval (b ∘ φ) (lowerB4 (polyFn P) j₀) = 0 := by
    rw [← eval_rename, hrB, map_mul, hb, zero_mul]
  rw [hA0, hB0, mul_zero, add_zero]

/-- **`c₀` lemma on a common factor.** If the irreducible `q`, of degree one in `v`, divides both
cleared polynomials of lower `j₀` on the family `φ`, then `q` divides the substituted cross
polynomial of upper `j₀` and upper `i` on the family, for every `c₀`. -/
theorem dvd_rename_crossSubst4_of_dvd_lowerAB [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → τ) {q : MvPolynomial τ K} {v : τ}
    (hq : Irreducible q) (hv : q.degreeOf v = 1) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (hA : q ∣ rename φ (lowerA4 (polyFn P) j₀)) (hB : q ∣ rename φ (lowerB4 (polyFn P) j₀))
    (c₀ : K) : q ∣ rename φ (crossSubst4 (polyFn P) j₀ c₀ i) := by
  refine dvd_of_irred_degreeOf_eq_one_of_eval_zero hq hv fun b hb ↦ ?_
  rw [eval_rename]
  exact indet_elim_pointwise h hij c₀ (b ∘ φ) (lowerRel_of_dvd φ hA hB c₀ b hb)

/-- **`c₀` lemma on a common factor, two upper faces.** Under the same hypotheses `q` divides the
cross polynomial of the upper faces `i, i' ≠ j₀`, both with `Z_{j₀} := c₀`. -/
theorem dvd_rename_crossSubstPair4_of_dvd_lowerAB [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → τ) {q : MvPolynomial τ K} {v : τ}
    (hq : Irreducible q) (hv : q.degreeOf v = 1) {j₀ i i' : Fin 5} (hi : j₀ ≠ i) (hi' : j₀ ≠ i')
    (hA : q ∣ rename φ (lowerA4 (polyFn P) j₀)) (hB : q ∣ rename φ (lowerB4 (polyFn P) j₀))
    (c₀ : K) : q ∣ rename φ (crossSubstPair4 (polyFn P) j₀ c₀ i i') := by
  refine dvd_of_irred_degreeOf_eq_one_of_eval_zero hq hv fun b hb ↦ ?_
  rw [eval_rename]
  exact indet_elim_pointwise_pair h hi hi' c₀ (b ∘ φ) (lowerRel_of_dvd φ hA hB c₀ b hb)

/-- **Graph device in divisibility form.** If the irreducible `q`, of degree one in `v`, divides
both cleared polynomials of lower `j₀` on the family `φ`, then for every pair of slot values
`c, c'`: `q` divides the two-point Wronskian of upper `i` in the slot of `Z_{j₀}`, or `q` divides
both cleared polynomials of upper `j₀`. -/
theorem dvd_rename_upperTwoPoint4_or_dvd_upper [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → τ) {q : MvPolynomial τ K} {v : τ}
    (hq : Irreducible q) (hv : q.degreeOf v = 1) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (hA : q ∣ rename φ (lowerA4 (polyFn P) j₀)) (hB : q ∣ rename φ (lowerB4 (polyFn P) j₀))
    (c c' : K) :
    q ∣ rename φ (upperTwoPoint4 (polyFn P) j₀ c c' i) ∨
      (q ∣ rename φ (upperA4 (polyFn P) j₀) ∧ q ∣ rename φ (upperB4 (polyFn P) j₀)) := by
  have hc := dvd_rename_crossSubst4_of_dvd_lowerAB h φ hq hv hij hA hB c
  have hc' := dvd_rename_crossSubst4_of_dvd_lowerAB h φ hq hv hij hA hB c'
  have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  have hUA : q ∣ rename φ (upperA4 (polyFn P) j₀) *
      rename φ (upperTwoPoint4 (polyFn P) j₀ c c' i) := by
    have hcomb := dvd_sub (Dvd.dvd.mul_left hc (rename φ (upperA4Subst (polyFn P) j₀ c' i)))
      (Dvd.dvd.mul_left hc' (rename φ (upperA4Subst (polyFn P) j₀ c i)))
    have heq : rename φ (upperA4 (polyFn P) j₀) * rename φ (upperTwoPoint4 (polyFn P) j₀ c c' i) =
        rename φ (upperA4Subst (polyFn P) j₀ c' i) * rename φ (crossSubst4 (polyFn P) j₀ c i) -
        rename φ (upperA4Subst (polyFn P) j₀ c i) * rename φ (crossSubst4 (polyFn P) j₀ c' i) := by
      simp only [upperTwoPoint4, crossSubst4, map_sub, map_mul]; ring
    rw [heq]; exact hcomb
  have hUB : q ∣ rename φ (upperB4 (polyFn P) j₀) *
      rename φ (upperTwoPoint4 (polyFn P) j₀ c c' i) := by
    have hcomb := dvd_sub (Dvd.dvd.mul_left hc (rename φ (upperB4Subst (polyFn P) j₀ c' i)))
      (Dvd.dvd.mul_left hc' (rename φ (upperB4Subst (polyFn P) j₀ c i)))
    have heq : rename φ (upperB4 (polyFn P) j₀) * rename φ (upperTwoPoint4 (polyFn P) j₀ c c' i) =
        rename φ (upperB4Subst (polyFn P) j₀ c' i) * rename φ (crossSubst4 (polyFn P) j₀ c i) -
        rename φ (upperB4Subst (polyFn P) j₀ c i) * rename φ (crossSubst4 (polyFn P) j₀ c' i) := by
      simp only [upperTwoPoint4, crossSubst4, map_sub, map_mul]; ring
    rw [heq]; exact hcomb
  by_cases hD : q ∣ rename φ (upperTwoPoint4 (polyFn P) j₀ c c' i)
  · exact Or.inl hD
  · exact Or.inr ⟨(hprime.dvd_or_dvd hUA).resolve_right hD, (hprime.dvd_or_dvd hUB).resolve_right hD⟩

end Family

/-- **Evaluation of the two-point Wronskian.** Where the lower slopes `j ≠ j₀, i` are nonzero, the
two-point Wronskian of upper `i` is the squared product of these slopes times the `2 × 2` minor of
`(topBSub P, topASub P)` at the upper-`i` profiles with the slot of `Z_{j₀}` set to `c` and `c'`. -/
theorem eval_upperTwoPoint4_of_lowerA4_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) {j₀ i : Fin 5} (hij : j₀ ≠ i) (c c' : K)
    (hA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval a (lowerA4 (polyFn P) j) ≠ 0) :
    let f : K → NonTop4 → K := fun c₀ v ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then a ⟨_, hw⟩
      else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
      else -eval a (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval a (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))
    eval a (upperTwoPoint4 (polyFn P) j₀ c c' i) =
      (∏ j ∈ (Finset.univ.erase i).erase j₀, eval a (lowerA4 (polyFn P) j)) ^ 2 *
        (eval (f c) (topBSub P) * eval (f c') (topASub P) -
          eval (f c') (topBSub P) * eval (f c) (topASub P)) := by
  dsimp only
  have hBc := eval_upperB4Subst_of_lowerA4_ne_zero hMA a hij c hA
  have hAc := eval_upperA4Subst_of_lowerA4_ne_zero hMA a hij c hA
  have hBc' := eval_upperB4Subst_of_lowerA4_ne_zero hMA a hij c' hA
  have hAc' := eval_upperA4Subst_of_lowerA4_ne_zero hMA a hij c' hA
  dsimp only at hBc hAc hBc' hAc'
  rw [upperTwoPoint4, map_sub, map_mul, map_mul, hBc, hAc, hBc', hAc']
  ring

end LeafBetaGraph

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
