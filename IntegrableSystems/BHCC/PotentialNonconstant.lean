module

public import IntegrableSystems.BHCC.PotentialTangency
public import IntegrableSystems.BHCC.RationalDifferential

/-!
# An original edge potential has a nonzero rational differential

For an irreducible equation depending on an edge variable, a constant potential contradicts
the original generic-in-solutions saturation condition. In characteristic zero, the associated
cleared differential is therefore nonzero.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Cube MvPolynomial PolynomialTangency RationalDifferential

variable {K : Type*} [Field K]

private theorem eq_zero_of_vanishes_on_open [Infinite K] {σ : Type*}
    {Q G : MvPolynomial σ K} (hG : G ≠ 0)
    (h : ∀ p : σ → K, eval p G ≠ 0 → eval p Q = 0) : Q = 0 := by
  have hmul : Q * G = 0 := by
    apply MvPolynomial.funext
    intro p
    by_cases hp : eval p G = 0 <;> simp [hp, h p]
  exact (mul_eq_zero.mp hmul).resolve_right hG

/-- A polynomially constant rational potential evaluates to that constant on its domain. -/
theorem RatFun2.eval_of_num_eq_C_mul_den {φ : RatFun2 K} {c x y : K}
    (h : φ.num = C c * φ.den) (hp : φ.Defined x y) : φ.eval x y = c := by
  change MvPolynomial.eval ![x, y] φ.num / MvPolynomial.eval ![x, y] φ.den = c
  rw [h, map_mul, eval_C, mul_div_cancel_right₀ c hp]

/-- If one potential is constant, every retained solution has an identically zero polynomial
section on that edge. This uses the original saturation condition, without regularity of R. -/
theorem PotentialLift.edgeRestrict_eq_zero_of_constant [Infinite K]
    {P : MvPolynomial (Vertex 4) K} {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) {f : Vertex 4 → K}
    (hP : eval f P = 0) (hh : eval f h ≠ 0) (w : Vertex 3) {c : K}
    (hc : (φ w).num = C c * (φ w).den) : edgeRestrict d w f P = 0 := by
  have hp : eval (edgePair d w f) (edgeRestrict d w f h) ≠ 0 := by
    simpa only [eval_edgeRestrict, replaceEdge_self] using hh
  apply eq_zero_of_vanishes_on_open (G := edgeRestrict d w f h)
    (fun hz ↦ hp (by rw [hz, map_zero]))
  intro q hq
  have hqh : eval (replaceEdge d w f q) h ≠ 0 := by rwa [eval_edgeRestrict] at hq
  have hphi (w' : Vertex 3) :
      (φ w').eval (edgePair d w' (replaceEdge d w f q) 0) (edgePair d w' (replaceEdge d w f q) 1) =
        (φ w').eval (edgePair d w' f 0) (edgePair d w' f 1) := by
    by_cases hw : w' = w
    · subst w'
      exact (RatFun2.eval_of_num_eq_C_mul_den hc ((hL.2 _ hqh).2.1 w)).trans
        (RatFun2.eval_of_num_eq_C_mul_den hc ((hL.2 f hh).2.1 w)).symm
    · rw [replaceEdge_other d hw]
  have hfZ : f ∈ SolLocus (polyFn P) 1 b := by
    simpa only [solLocus_one, Set.mem_ofPred_eq, polyFn] using hP
  have hqZ := (hL.saturated hqh hh hphi).mpr hfZ
  simpa only [solLocus_one, Set.mem_ofPred_eq, polyFn, eval_edgeRestrict] using hqZ

/-- For an irreducible equation depending on the lower endpoint of an edge, an original
identity-gauge lift cannot use a constant rational potential on that edge. -/
theorem PotentialLift.num_ne_C_mul_den [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hirr : Irreducible P) {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) (w : Vertex 3)
    (hv : Fin.insertNth d false w ∈ P.vars) (c : K) : (φ w).num ≠ C c * (φ w).den := by
  intro hc
  have hnd : ¬ P ∣ pderiv (Fin.insertNth d false w) P :=
    (not_dvd_pderiv_of_charZero (P := P) hv).2
  have hnot : ¬ P ∣ h := by
    rintro ⟨q, hq⟩
    obtain ⟨a, haZ, hah⟩ := hL.1.nonempty
    have haP : eval a P = 0 := by
      simpa only [solLocus_one, Set.mem_ofPred_eq, polyFn] using haZ
    exact hah (by simp [hq, haP])
  obtain ⟨f, hfP, hfp⟩ := GenericUniqueSolvability.exists_zero_avoiding hirr
    (hirr.prime.not_dvd_mul hnot hnd)
  have hprod : eval f h * eval f (pderiv (Fin.insertNth d false w) P) ≠ 0 := by
    simpa only [map_mul] using hfp
  have hz := hL.edgeRestrict_eq_zero_of_constant hfP (left_ne_zero_of_mul hprod) w hc
  have hd := eval_pderiv_edgeRestrict d w f P false
  exact right_ne_zero_of_mul hprod (by simpa only [hz, map_zero] using hd.symm)

/-- The cleared differential of each original identity-gauge edge potential is nonzero for an
irreducible equation depending on that edge's lower vertex, in characteristic zero. -/
theorem PotentialLift.exists_differentialNumerator_ne_zero [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hirr : Irreducible P) {d : Fin 4} {b : Bool}
    {φ : Vertex 3 → RatFun2 K} {R : (Vertex 3 → K) → Prop} {h : MvPolynomial (Vertex 4) K}
    (hL : PotentialLift (polyFn P) d 1 b φ R h) (w : Vertex 3)
    (hv : Fin.insertNth d false w ∈ P.vars) :
    ∃ i : Fin 2, differentialNumerator (φ w).num (φ w).den i ≠ 0 := by
  have hden : (φ w).den ≠ 0 := by
    obtain ⟨f, _, hh⟩ := hL.1.nonempty
    have hd := (hL.2 f hh).2.1 w
    intro hz
    simp [RatFun2.Defined, hz] at hd
  by_contra! hdiff
  obtain ⟨c, hc⟩ := exists_eq_C_mul_of_differentialNumerator_zero hden hdiff
  exact hL.num_ne_C_mul_den hirr w hv c hc

end IntegrableSystems.BHCC
