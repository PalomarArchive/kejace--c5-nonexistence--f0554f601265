module

public import IntegrableSystems.BHCC.PolynomialTangency
public import IntegrableSystems.BHCC.FibreEscape

/-!
# Tangency forced by the original potential-lift predicate

The lower relation remains an arbitrary predicate. No regularity or degree assumption is added
to it or to the supplied rational potentials.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial PolynomialTangency

variable {K : Type*} [Field K]

omit [Field K] in
private theorem pair_eta (p : Fin 2 → K) : ![p 0, p 1] = p := by
  funext i
  fin_cases i <;> rfl

/-- A cleared equality of rational potential values is an actual equality off both poles. -/
theorem RatFun2.eval_eq_of_cross (φ : RatFun2 K) {p q : Fin 2 → K}
    (hp : MvPolynomial.eval p φ.den ≠ 0) (hq : MvPolynomial.eval q φ.den ≠ 0)
    (h : MvPolynomial.eval p φ.num * MvPolynomial.eval q φ.den =
      MvPolynomial.eval q φ.num * MvPolynomial.eval p φ.den) :
    φ.eval (p 0) (p 1) = φ.eval (q 0) (q 1) := by
  simpa only [RatFun2.eval, pair_eta] using (div_eq_div_iff hp hq).mpr h

/-- At any retained solution, an original potential lift in the identity gauge forces the
edge section of the equation to be tangent to the supplied rational potential fibre. -/
theorem PotentialLift.edge_tangent_identity [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) {f : Vertex 4 → K}
    (hP : eval f P = 0) (hh : eval f h ≠ 0) (w : Vertex 3) (i j : Fin 2) :
    let p := edgePair d w f
    let Q := edgeRestrict d w f P
    eval p (differentialNumerator (φ w).num (φ w).den i) * eval p (pderiv j Q) -
      eval p (differentialNumerator (φ w).num (φ w).den j) * eval p (pderiv i Q) = 0 := by
  refine rational_fibre_tangent (φ w).num (φ w).den (edgeRestrict d w f P)
    (edgeRestrict d w f h) (edgePair d w f) ?_ ?_ i j
  · simpa only [eval_edgeRestrict, replaceEdge_self] using hh
  · intro q hq heq
    have hqh : eval (replaceEdge d w f q) h ≠ 0 := by
      rwa [eval_edgeRestrict] at hq
    have hqD : eval q (φ w).den ≠ 0 := by
      have hd := (hL.2 (replaceEdge d w f q) hqh).2.1 w
      change eval (edgePair d w (replaceEdge d w f q)) (φ w).den ≠ 0 at hd
      rwa [edgePair_replaceEdge] at hd
    have hphi (w' : Vertex 3) :
        (φ w').eval (edgePair d w' (replaceEdge d w f q) 0) (edgePair d w' (replaceEdge d w f q) 1) =
          (φ w').eval (edgePair d w' f 0) (edgePair d w' f 1) := by
      by_cases hw : w' = w
      · subst w'
        rw [edgePair_replaceEdge]
        exact (φ w).eval_eq_of_cross hqD ((hL.2 f hh).2.1 w) heq
      · rw [replaceEdge_other d hw]
    have hfZ : f ∈ SolLocus (polyFn P) 1 b := by
      simpa only [solLocus_one, Set.mem_ofPred_eq, polyFn] using hP
    have hqZ := (hL.saturated hqh hh hphi).mpr hfZ
    simpa only [solLocus_one, Set.mem_ofPred_eq, polyFn, eval_edgeRestrict] using hqZ

/-- Restricting to an edge commutes with differentiating at either end of that edge. -/
theorem pderiv_edgeRestrict (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) (ε : Bool) :
    pderiv (if ε then (1 : Fin 2) else 0) (edgeRestrict d w f P) =
      edgeRestrict d w f (pderiv (Fin.insertNth d ε w) P) := by
  classical
  unfold edgeRestrict
  refine pderiv_aeval_of_coordinate _ _ _ ?_ P
  intro v
  have hne : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := by
    intro h
    simpa using congrFun h d
  cases ε <;> by_cases hv1 : v = Fin.insertNth d true w <;>
    by_cases hv0 : v = Fin.insertNth d false w <;> simp [hv1, hv0, hne]

/-- At the original point, an edge-restricted derivative is the corresponding vertex derivative. -/
theorem eval_pderiv_edgeRestrict (d : Fin 4) (w : Vertex 3) (f : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) (ε : Bool) :
    eval (edgePair d w f) (pderiv (if ε then (1 : Fin 2) else 0) (edgeRestrict d w f P)) =
      eval f (pderiv (Fin.insertNth d ε w) P) := by
  rw [pderiv_edgeRestrict, eval_edgeRestrict, replaceEdge_self]

/-- Embed a two-variable polynomial at the two endpoints of a chosen edge. -/
noncomputable def edgeEmbed (d : Fin 4) (w : Vertex 3) (P : MvPolynomial (Fin 2) K) :
    MvPolynomial (Vertex 4) K :=
  rename ![Fin.insertNth d false w, Fin.insertNth d true w] P

/-- Evaluation of an embedded edge polynomial reads exactly that edge pair. -/
theorem eval_edgeEmbed (d : Fin 4) (w : Vertex 3) (P : MvPolynomial (Fin 2) K)
    (f : Vertex 4 → K) : eval f (edgeEmbed d w P) = eval (edgePair d w f) P := by
  rw [edgeEmbed, eval_rename]
  apply congrArg (fun u : Fin 2 → K ↦ eval u P)
  funext i
  fin_cases i <;> rfl

/-- The polynomial obtained by applying the cleared rational-fibre tangent field to P. -/
noncomputable def edgeTangencyPolynomial (P : MvPolynomial (Vertex 4) K)
    (d : Fin 4) (w : Vertex 3) (φ : RatFun2 K) : MvPolynomial (Vertex 4) K :=
  edgeEmbed d w (differentialNumerator φ.num φ.den 0) * pderiv (Fin.insertNth d true w) P -
    edgeEmbed d w (differentialNumerator φ.num φ.den 1) * pderiv (Fin.insertNth d false w) P

/-- The cleared tangent-field polynomial vanishes at every retained solution of an original
identity-gauge potential lift. -/
theorem PotentialLift.eval_edgeTangencyPolynomial_eq_zero [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) {f : Vertex 4 → K}
    (hP : eval f P = 0) (hh : eval f h ≠ 0) (w : Vertex 3) :
    eval f (edgeTangencyPolynomial P d w (φ w)) = 0 := by
  have ht := hL.edge_tangent_identity hP hh w 0 1
  have h0 := eval_pderiv_edgeRestrict d w f P false
  have h1 := eval_pderiv_edgeRestrict d w f P true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  simpa only [edgeTangencyPolynomial, map_sub, map_mul, eval_edgeEmbed, h0, h1] using ht

/-- An original identity-gauge potential lift makes the cleared rational-fibre tangent field
preserve the principal ideal of an irreducible equation. The equation and potentials may have
arbitrary degree; the lower relation remains arbitrary. -/
theorem PotentialLift.dvd_edgeTangencyPolynomial [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hirr : Irreducible P) {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) (w : Vertex 3) :
    P ∣ edgeTangencyPolynomial P d w (φ w) := by
  have hnot : ¬ P ∣ h := by
    rintro ⟨q, hq⟩
    obtain ⟨f, hfZ, hfh⟩ := hL.1.nonempty
    have hfP : eval f P = 0 := by
      simpa only [solLocus_one, Set.mem_ofPred_eq, polyFn] using hfZ
    exact hfh (by simp [hq, hfP])
  exact dvd_of_vanishes_on_open hirr hnot
    (fun f hf hh ↦ hL.eval_edgeTangencyPolynomial_eq_zero hf hh w)

/-- An embedded edge polynomial has degree zero at every vertex outside the edge. -/
theorem degreeOf_edgeEmbed_of_ne (d : Fin 4) (w : Vertex 3) (F : MvPolynomial (Fin 2) K)
    {v : Vertex 4} (h0 : v ≠ Fin.insertNth d false w) (h1 : v ≠ Fin.insertNth d true w) :
    (edgeEmbed d w F).degreeOf v = 0 := by
  classical
  by_contra h
  have hv : v ∈ (edgeEmbed d w F).vars := mem_vars_iff_degreeOf_ne_zero.mpr h
  obtain ⟨k, _, hk⟩ := mem_vars_rename (fun k : Fin 2 ↦
    (![Fin.insertNth d false w, Fin.insertNth d true w] : Fin 2 → Vertex 4) k) F hv
  fin_cases k
  · exact h0 hk.symm
  · exact h1 hk.symm

/-- The cleared tangent field does not increase degree outside its two edge variables. -/
theorem degreeOf_edgeTangencyPolynomial_le (P : MvPolynomial (Vertex 4) K)
    (d : Fin 4) (w : Vertex 3) (φ : RatFun2 K) {v : Vertex 4}
    (h0 : v ≠ Fin.insertNth d false w) (h1 : v ≠ Fin.insertNth d true w) :
    (edgeTangencyPolynomial P d w φ).degreeOf v ≤ P.degreeOf v := by
  refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le v _ _).trans ?_
    simpa only [degreeOf_edgeEmbed_of_ne d w _ h0 h1, zero_add] using
      degreeOf_pderiv_le P v (Fin.insertNth d true w)
  · refine (degreeOf_mul_le v _ _).trans ?_
    simpa only [degreeOf_edgeEmbed_of_ne d w _ h0 h1, zero_add] using
      degreeOf_pderiv_le P v (Fin.insertNth d false w)

/-- An original identity-gauge lift gives a polynomial cofactor supported only on the chosen
edge. This is the cofactor restriction needed before comparing the other-variable coefficients. -/
theorem PotentialLift.exists_edge_cofactor [IsAlgClosed K]
    {P : MvPolynomial (Vertex 4) K} (hirr : Irreducible P) {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) (w : Vertex 3) :
    ∃ H : MvPolynomial (Vertex 4) K, edgeTangencyPolynomial P d w (φ w) = P * H ∧
      ∀ v, v ≠ Fin.insertNth d false w → v ≠ Fin.insertNth d true w → v ∉ H.vars := by
  obtain ⟨H, hH⟩ := hL.dvd_edgeTangencyPolynomial hirr w
  refine ⟨H, hH, ?_⟩
  intro v h0 h1 hv
  have hH0 : H ≠ 0 := by
    intro hz
    simp [hz] at hv
  have hdeg := degreeOf_edgeTangencyPolynomial_le P d w (φ w) h0 h1
  rw [hH, degreeOf_mul_eq hirr.ne_zero hH0] at hdeg
  exact (mem_vars_iff_degreeOf_ne_zero.mp hv) (by omega)

end IntegrableSystems.BHCC
