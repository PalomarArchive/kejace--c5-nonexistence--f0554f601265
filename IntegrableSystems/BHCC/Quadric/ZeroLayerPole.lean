module

public import IntegrableSystems.BHCC.Quadric.ZeroLayerBase
public import IntegrableSystems.BHCC.Quadric.ZeroLayerJacobian
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Z1: Zero-layer exclusion when `layerA P = 0`, `layerB P ≠ 0`, and `r ≠ 0`

Formalization of `docs/conjectures/o1-zero-layer-reciprocal-reduction.md` and
`docs/conjectures/o1-zero-layer-pole-exclusion.md`:
over a characteristic-zero field `K`, an irreducible, full-support, consistent multiaffine
quadric `P` cannot satisfy `layerA P = 0`, `layerB P ≠ 0`, and `∃ n, rCoeff P n ≠ 0`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section Helpers

/-- Any nonzero element of a vector space over a field admits a separating linear functional. -/
theorem exists_linearMap_ne_zero' {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    {q : V} (hq : q ≠ 0) : ∃ ψ : V →ₗ[E] E, ψ q ≠ 0 := by
  let b := Module.Basis.ofVectorSpace E V
  have hrepr : b.repr q ≠ 0 := fun h0 ↦ hq (b.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, b.repr q i ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
  exact ⟨b.coord i, hi⟩

/-- If `L` is prime of total degree `≤ 1` and divides a nonzero polynomial `f` of total degree
`≤ 1`, then `f = C c * L` for some `c ≠ 0`. -/
theorem eq_C_mul_of_prime_dvd_deg_le_one {E σ : Type*} [Field E] [DecidableEq σ]
    {L f : MvPolynomial σ E} (hLp : Prime L) (hL : L.totalDegree ≤ 1)
    (hf : f.totalDegree ≤ 1) (hf0 : f ≠ 0) (hdvd : L ∣ f) :
    ∃ c : E, c ≠ 0 ∧ f = MvPolynomial.C c * L := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : σ, L.coeff (Finsupp.single y 1) ≠ 0 := by
    by_contra hall; push Not at hall
    have hdeg0 : L.totalDegree = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      have hle : ∑ u ∈ d.support, d u ≤ 1 := (le_totalDegree hd).trans hL
      by_cases hd0 : d = 0
      · subst hd0; simp
      · obtain ⟨y, rfl⟩ : ∃ y, d = Finsupp.single y 1 := by
          obtain ⟨y, hym⟩ := Finsupp.support_nonempty_iff.mpr hd0
          have hypos : 0 < d y := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hym)
          have hyle := Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hym
          have hyeq : d y = 1 := by omega
          refine ⟨y, ?_⟩
          ext u; by_cases huy : u = y
          · subst huy; simp [hyeq]
          · rw [Finsupp.single_eq_of_ne huy]
            by_contra hunz
            have hum : u ∈ d.support := Finsupp.mem_support_iff.mpr hunz
            have hpair := Finset.add_le_sum (s := d.support) (f := fun x ↦ d x)
              (fun _ _ ↦ Nat.zero_le _) hym hum (Ne.symm huy)
            have hupos : 0 < d u := Nat.pos_of_ne_zero hunz; omega
        exact absurd (hall y) (mem_support_iff.mp hd)
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    have hc0 : L.coeff 0 ≠ 0 := fun h0 ↦ hLp.ne_zero (by rw [hC, h0, map_zero])
    exact hLp.not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
  obtain ⟨c, hc⟩ := eq_C_mul_of_dvd_totalDegree_le_one hL hf hy hdvd
  have hc0 : c ≠ 0 := fun h0 ↦ hf0 (by rw [hc, h0, map_zero, zero_mul])
  exact ⟨c, hc0, hc⟩

/-- Two `K`-algebra homomorphisms from `MvPolynomial σ K` agree on `p` if they agree on all
variables in `p.vars`. -/
theorem algHom_congr_of_vars {K σ R : Type*} [CommSemiring K] [CommSemiring R] [Algebra K R]
    [DecidableEq σ] {φ ψ : MvPolynomial σ K →ₐ[K] R} {p : MvPolynomial σ K}
    (h : ∀ v ∈ p.vars, φ (MvPolynomial.X v) = ψ (MvPolynomial.X v)) :
    φ p = ψ p := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, ← algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
    map_finsuppProd, map_finsuppProd]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  dsimp only
  rw [map_pow, map_pow, h v ((mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩)]

/-- Variables appearing in `aeval f p` come from `f v` for `v ∈ p.vars`. -/
theorem vars_aeval_subset'' {K σ τ : Type*} [CommRing K] [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    (MvPolynomial.aeval f p).vars ⊆ p.vars.biUnion (fun v ↦ (f v).vars) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (vars_sum_subset _ _).trans ?_
  intro t ht
  obtain ⟨d, hd, htd⟩ := Finset.mem_biUnion.mp ht
  rw [MvPolynomial.monomial_eq, map_mul, aeval_C, algebraMap_eq, map_finsuppProd] at htd
  have h1 := vars_mul _ _ htd
  rw [vars_C, Finset.empty_union] at h1
  have hprod_sub : ∀ s : Finset σ, (∏ v ∈ s, MvPolynomial.aeval f ((X v : MvPolynomial σ K) ^ d v)).vars ⊆
      s.biUnion fun v ↦ (f v).vars := by
    intro s
    refine Finset.induction_on s (by simp [vars_one]) ?_
    intro a s ha ih
    rw [Finset.prod_insert ha, Finset.biUnion_insert]
    refine (vars_mul _ _).trans (Finset.union_subset_union ?_ ih)
    rw [map_pow, aeval_X]
    exact vars_pow _ _
  have h2 := hprod_sub d.support h1
  obtain ⟨v, hv, htv⟩ := Finset.mem_biUnion.mp h2
  exact Finset.mem_biUnion.mpr ⟨v, (mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩, htv⟩

/-- Every variable appearing in `lowPart P` lies in `lowVerts` (weight `≤ 2`). -/
theorem lowPart_vars_subset' {K : Type*} [Field K] (P : MvPolynomial (Vertex 4) K) :
    (lowPart P).vars ⊆ lowVerts := by
  intro v hv
  have h1 := vars_aeval_subset'' _ P hv
  obtain ⟨u, _, hvu⟩ := Finset.mem_biUnion.mp h1
  split_ifs at hvu with hle
  · rw [vars_X, Finset.mem_singleton] at hvu
    subst hvu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩
  · simp [vars_0] at hvu

/-- Algebraic cross-multiplication step `(a - l * c) * d = (b - l * d) * c` from `a * d = b * c`,
polymorphic over any commutative ring to avoid heavy ring-instance elaboration. -/
theorem poly_sub_mul_cross {R : Type*} [CommRing R] {a b c d l : R}
    (h : a * d = b * c) :
    (a - l * c) * d = (b - l * d) * c := by
  rw [sub_mul, sub_mul, h]
  ring

end Helpers

section ReciprocalAlgebra

variable {E : Type*} [Field E] [CharZero E]

/-- Formal cleared denominator `D_i(w) = ∑_{j ≠ i} r_{d_i(j)} ∏_{l ≠ i, j} w_l`. -/
noncomputable def Dform (r : Fin 4 → E) (i : Fin 5) : MvPolynomial (Fin 5) E :=
  ∑ j ∈ Finset.univ.erase i,
    C (r (dIdx i j)) * ∏ l ∈ (Finset.univ.erase i).erase j, X l

/-- Formal cleared quadratic numerator `N_i(w) = ∑_{j < k, j,k ≠ i} s_{d_i(j), d_i(k)} ∏_{l ≠ i,j,k} w_l`. -/
noncomputable def Nform (s : Fin 4 → Fin 4 → E) (i : Fin 5) : MvPolynomial (Fin 5) E :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
    if j < k then
      C (s (dIdx i j) (dIdx i k)) * ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, X l
    else 0

/-- Formal cleared linear numerator `M_i(w) = ∑_{j ≠ i} c_{d_i(j)} ∏_{l ≠ i, j} w_l`. -/
noncomputable def Mform (c : Fin 4 → E) (i : Fin 5) : MvPolynomial (Fin 5) E :=
  ∑ j ∈ Finset.univ.erase i,
    C (c (dIdx i j)) * ∏ l ∈ (Finset.univ.erase i).erase j, X l

omit [CharZero E] in
private theorem eval_Dform_one_zero [CharZero E] (r : Fin 4 → E) {i a : Fin 5} (hai : a ≠ i)
    (w : Fin 5 → E) (hwa : w a = 0) :
    MvPolynomial.eval w (Dform r i) =
      r (dIdx i a) * ∏ l ∈ (Finset.univ.erase i).erase a, w l := by
  rw [Dform, map_sum]
  rw [Finset.sum_eq_single a]
  · simp [map_mul, eval_C, map_prod]
  · intro j hj hja
    rw [map_mul, eval_C, map_prod]
    have ha_mem : a ∈ (Finset.univ.erase i).erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm hja, Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩⟩
    rw [Finset.prod_eq_zero ha_mem (by simp [hwa]), mul_zero]
  · intro ha'; exact absurd (Finset.mem_erase.mpr ⟨hai, Finset.mem_univ a⟩) ha'

private theorem eval_Mform_one_zero (c : Fin 4 → E) {i a : Fin 5} (hai : a ≠ i)
    (w : Fin 5 → E) (hwa : w a = 0) :
    MvPolynomial.eval w (Mform c i) =
      c (dIdx i a) * ∏ l ∈ (Finset.univ.erase i).erase a, w l :=
  eval_Dform_one_zero c hai w hwa

private theorem eval_Dform_two_zeros (r : Fin 4 → E) {i a b : Fin 5}
    (hai : a ≠ i) (hbi : b ≠ i) (hab : a ≠ b)
    (w : Fin 5 → E) (hwa : w a = 0) (hwb : w b = 0) :
    MvPolynomial.eval w (Dform r i) = 0 := by
  rw [eval_Dform_one_zero r hai w hwa]
  have hb_mem : b ∈ (Finset.univ.erase i).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_erase.mpr ⟨hbi, Finset.mem_univ b⟩⟩
  rw [Finset.prod_eq_zero hb_mem hwb, mul_zero]

omit [CharZero E] in
private theorem eval_Nform_two_zeros [CharZero E] {s : Fin 4 → Fin 4 → E} (hsymm : ∀ a b, s a b = s b a)
    {i a b : Fin 5} (hai : a ≠ i) (hbi : b ≠ i) (hab : a ≠ b)
    (w : Fin 5 → E) (hwa : w a = 0) (hwb : w b = 0) :
    MvPolynomial.eval w (Nform s i) =
      s (dIdx i a) (dIdx i b) * ∏ l ∈ ((Finset.univ.erase i).erase a).erase b, w l := by
  have helper : ∀ {p q : Fin 5}, p ≠ i → q ≠ i → p < q → w p = 0 → w q = 0 →
      MvPolynomial.eval w (Nform s i) =
        s (dIdx i p) (dIdx i q) * ∏ l ∈ ((Finset.univ.erase i).erase p).erase q, w l := by
    intro p q hpi hqi hpq hwp hwq
    rw [Nform, map_sum]
    rw [Finset.sum_eq_single p]
    · rw [map_sum, Finset.sum_eq_single q]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h]
        simp [map_mul, eval_C, map_prod]
      · intro k hk hkq
        by_cases hpk : p < k
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpk h, map_mul, eval_C, map_prod]
          have hq_mem : q ∈ ((Finset.univ.erase i).erase p).erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hkq, Finset.mem_erase.mpr
              ⟨ne_of_gt hpq, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩⟩⟩
          rw [Finset.prod_eq_zero hq_mem (by simp [hwq]), mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpk, map_zero]
      · intro hq'; exact absurd (Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩) hq'
    · intro j hj hjp
      rw [map_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      by_cases hjk : j < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, map_mul, eval_C, map_prod]
        by_cases hkp : k = p
        · have hq_mem : q ∈ ((Finset.univ.erase i).erase j).erase k := by
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ q⟩⟩⟩
            · rw [hkp]; exact ne_of_gt hpq
            · exact ne_of_gt (lt_trans (hkp ▸ hjk) hpq)
          rw [Finset.prod_eq_zero hq_mem (by simp [hwq]), mul_zero]
        · have hp_mem : p ∈ ((Finset.univ.erase i).erase j).erase k :=
            Finset.mem_erase.mpr ⟨Ne.symm hkp, Finset.mem_erase.mpr ⟨Ne.symm hjp,
              Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩⟩⟩
          rw [Finset.prod_eq_zero hp_mem (by simp [hwp]), mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, map_zero]
    · intro hp'; exact absurd (Finset.mem_erase.mpr ⟨hpi, Finset.mem_univ p⟩) hp'
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact helper hai hbi hlt hwa hwb
  · rw [helper hbi hai hgt hwb hwa, hsymm, Finset.erase_right_comm]

omit [CharZero E] in
/-- Duality criterion for the image of a finite linear map `(σ → E) → (Fin m → E)`:
a vector `w : Fin m → E` lies in the image of `v ↦ (i ↦ ∑ x, a i x * v x)` whenever
`w` annihilates every linear relation among the rows `a i`. -/
theorem exists_eval_eq_of_annihilator [CharZero E] {σ : Type*} [Fintype σ] [DecidableEq σ] {m : ℕ}
    (a : Fin m → (σ → E)) (w : Fin m → E)
    (hann : ∀ lam : Fin m → E, (∑ i : Fin m, lam i • a i = 0) → ∑ i : Fin m, lam i * w i = 0) :
    ∃ v : σ → E, ∀ i : Fin m, ∑ x : σ, a i x * v x = w i := by
  classical
  let T : (σ → E) →ₗ[E] (Fin m → E) :=
    { toFun := fun v i ↦ ∑ x : σ, a i x * v x
      map_add' := fun v₁ v₂ ↦ by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        funext i; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring }
  by_contra hnot
  have hwU : w ∉ LinearMap.range T := by
    intro ⟨v, hv⟩
    exact hnot ⟨v, fun i ↦ congrFun hv i⟩
  have hq0 : (LinearMap.range T).mkQ w ≠ 0 := by
    intro h0
    exact hwU ((Submodule.Quotient.mk_eq_zero _).mp h0)
  obtain ⟨φ, hφ⟩ := exists_linearMap_ne_zero' (E := E) hq0
  let f : (Fin m → E) →ₗ[E] E := φ.comp (LinearMap.range T).mkQ
  let lam : Fin m → E := fun i ↦ f (Pi.single i 1)
  have hrel : ∑ i : Fin m, lam i • a i = 0 := by
    funext x
    have hmem : T (Pi.single x 1) ∈ LinearMap.range T := ⟨Pi.single x 1, rfl⟩
    have hf0 : f (T (Pi.single x 1)) = 0 := by
      simp [f, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
    have hTx : T (Pi.single x 1) = ∑ i : Fin m, a i x • Pi.single i (1 : E) := by
      funext i
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro y _ hyx; simp [Pi.single_eq_of_ne hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [hTx, map_sum] at hf0
    simp only [map_smul, smul_eq_mul] at hf0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [lam, mul_comm] using hf0
  have hfw : f w = ∑ i : Fin m, lam i * w i := by
    have hw_eq : w = ∑ i : Fin m, w i • Pi.single i (1 : E) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    conv_lhs => rw [hw_eq]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [lam, mul_comm]
  exact hφ (by rw [← LinearMap.comp_apply, show φ.comp (LinearMap.range T).mkQ = f from rfl, hfw]; exact hann lam hrel)

omit [CharZero E] in
private theorem eval_Dform_0 [CharZero E] (r : Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Dform r 0) =
      r 0 * (w 2 * w 3 * w 4) + r 1 * (w 1 * w 3 * w 4) +
      r 2 * (w 1 * w 2 * w 4) + r 3 * (w 1 * w 2 * w 3) := by
  simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X]
  have h1 : (∑ j ∈ Finset.univ.erase (0 : Fin 5),
      r (dIdx 0 j) * ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, w l) =
      ∑ j : Fin 4, r j * ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove j), w l := by
    symm
    refine Finset.sum_bij (fun n _ ↦ (0 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 0 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 0 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun n _ ↦ by rw [dIdx_succAbove])
  rw [h1, Fin.sum_univ_four]
  have e1 : ((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 0)) = {2, 3, 4} := by decide
  have e2 : ((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 1)) = {1, 3, 4} := by decide
  have e3 : ((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 2)) = {1, 2, 4} := by decide
  have e4 : ((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 3)) = {1, 2, 3} := by decide
  rw [e1, e2, e3, e4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Dform_1 [CharZero E] (r : Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Dform r 1) =
      r 0 * (w 2 * w 3 * w 4) + r 1 * (w 0 * w 3 * w 4) +
      r 2 * (w 0 * w 2 * w 4) + r 3 * (w 0 * w 2 * w 3) := by
  simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X]
  have h1 : (∑ j ∈ Finset.univ.erase (1 : Fin 5),
      r (dIdx 1 j) * ∏ l ∈ (Finset.univ.erase (1 : Fin 5)).erase j, w l) =
      ∑ j : Fin 4, r j * ∏ l ∈ (Finset.univ.erase (1 : Fin 5)).erase ((1 : Fin 5).succAbove j), w l := by
    symm
    refine Finset.sum_bij (fun n _ ↦ (1 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 1 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 1 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun n _ ↦ by rw [dIdx_succAbove])
  rw [h1, Fin.sum_univ_four]
  have e1 : ((Finset.univ.erase (1 : Fin 5)).erase ((1 : Fin 5).succAbove 0)) = {2, 3, 4} := by decide
  have e2 : ((Finset.univ.erase (1 : Fin 5)).erase ((1 : Fin 5).succAbove 1)) = {0, 3, 4} := by decide
  have e3 : ((Finset.univ.erase (1 : Fin 5)).erase ((1 : Fin 5).succAbove 2)) = {0, 2, 4} := by decide
  have e4 : ((Finset.univ.erase (1 : Fin 5)).erase ((1 : Fin 5).succAbove 3)) = {0, 2, 3} := by decide
  rw [e1, e2, e3, e4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Dform_2 [CharZero E] (r : Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Dform r 2) =
      r 0 * (w 1 * w 3 * w 4) + r 1 * (w 0 * w 3 * w 4) +
      r 2 * (w 0 * w 1 * w 4) + r 3 * (w 0 * w 1 * w 3) := by
  simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X]
  have h1 : (∑ j ∈ Finset.univ.erase (2 : Fin 5),
      r (dIdx 2 j) * ∏ l ∈ (Finset.univ.erase (2 : Fin 5)).erase j, w l) =
      ∑ j : Fin 4, r j * ∏ l ∈ (Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove j), w l := by
    symm
    refine Finset.sum_bij (fun n _ ↦ (2 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 2 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 2 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun n _ ↦ by rw [dIdx_succAbove])
  rw [h1, Fin.sum_univ_four]
  have e1 : ((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 0)) = {1, 3, 4} := by decide
  have e2 : ((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 1)) = {0, 3, 4} := by decide
  have e3 : ((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 2)) = {0, 1, 4} := by decide
  have e4 : ((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 3)) = {0, 1, 3} := by decide
  rw [e1, e2, e3, e4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Dform_3 [CharZero E] (r : Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Dform r 3) =
      r 0 * (w 1 * w 2 * w 4) + r 1 * (w 0 * w 2 * w 4) +
      r 2 * (w 0 * w 1 * w 4) + r 3 * (w 0 * w 1 * w 2) := by
  simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X]
  have h1 : (∑ j ∈ Finset.univ.erase (3 : Fin 5),
      r (dIdx 3 j) * ∏ l ∈ (Finset.univ.erase (3 : Fin 5)).erase j, w l) =
      ∑ j : Fin 4, r j * ∏ l ∈ (Finset.univ.erase (3 : Fin 5)).erase ((3 : Fin 5).succAbove j), w l := by
    symm
    refine Finset.sum_bij (fun n _ ↦ (3 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 3 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 3 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun n _ ↦ by rw [dIdx_succAbove])
  rw [h1, Fin.sum_univ_four]
  have e1 : ((Finset.univ.erase (3 : Fin 5)).erase ((3 : Fin 5).succAbove 0)) = {1, 2, 4} := by decide
  have e2 : ((Finset.univ.erase (3 : Fin 5)).erase ((3 : Fin 5).succAbove 1)) = {0, 2, 4} := by decide
  have e3 : ((Finset.univ.erase (3 : Fin 5)).erase ((3 : Fin 5).succAbove 2)) = {0, 1, 4} := by decide
  have e4 : ((Finset.univ.erase (3 : Fin 5)).erase ((3 : Fin 5).succAbove 3)) = {0, 1, 2} := by decide
  rw [e1, e2, e3, e4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 4 by decide, show (2 : Fin 5) ≠ 4 by decide,
    or_self, not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Dform_4 [CharZero E] (r : Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Dform r 4) =
      r 0 * (w 1 * w 2 * w 3) + r 1 * (w 0 * w 2 * w 3) +
      r 2 * (w 0 * w 1 * w 3) + r 3 * (w 0 * w 1 * w 2) := by
  simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X]
  have h1 : (∑ j ∈ Finset.univ.erase (4 : Fin 5),
      r (dIdx 4 j) * ∏ l ∈ (Finset.univ.erase (4 : Fin 5)).erase j, w l) =
      ∑ j : Fin 4, r j * ∏ l ∈ (Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove j), w l := by
    symm
    refine Finset.sum_bij (fun n _ ↦ (4 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 4 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 4 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun n _ ↦ by rw [dIdx_succAbove])
  rw [h1, Fin.sum_univ_four]
  have e1 : ((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 0)) = {1, 2, 3} := by decide
  have e2 : ((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 1)) = {0, 2, 3} := by decide
  have e3 : ((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 2)) = {0, 1, 3} := by decide
  have e4 : ((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 3)) = {0, 1, 2} := by decide
  rw [e1, e2, e3, e4]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 3 by decide,
    or_self, not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Nform_0 [CharZero E] (s : Fin 4 → Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Nform s 0) =
      s 0 1 * (w 3 * w 4) + s 0 2 * (w 2 * w 4) + s 0 3 * (w 2 * w 3) +
      s 1 2 * (w 1 * w 4) + s 1 3 * (w 1 * w 3) + s 2 3 * (w 1 * w 2) := by
  have h1 : MvPolynomial.eval w (Nform s 0) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if a < b then
          s a b * ∏ l ∈ ((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove a)).erase ((0 : Fin 5).succAbove b), w l
        else 0 := by
    rw [Nform, map_sum]
    symm
    refine Finset.sum_bij (fun n _ ↦ (0 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 0 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 0 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun a _ ↦ ?_)
    rw [map_sum]
    refine Finset.sum_bij (fun n _ ↦ (0 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 0 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun k hk ↦ ⟨dIdx 0 k, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hk).1⟩)
      (fun b _ ↦ ?_)
    by_cases hab : a < b
    · have hab' : (0 : Fin 5).succAbove a < (0 : Fin 5).succAbove b :=
        Fin.succAbove_lt_succAbove_iff.mpr hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, ite_eq_left_iff.mpr fun h ↦ absurd hab' h,
        map_mul, eval_C, map_prod, dIdx_succAbove, dIdx_succAbove]
      simp [eval_X]
    · have hab' : ¬ (0 : Fin 5).succAbove a < (0 : Fin 5).succAbove b := fun h ↦
        hab (Fin.succAbove_lt_succAbove_iff.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, ite_eq_right_iff.mpr fun h ↦ absurd h hab', map_zero]
  rw [h1]
  simp only [Fin.sum_univ_four]
  have e01 : (((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 0)).erase ((0 : Fin 5).succAbove 1)) = {3, 4} := by decide
  have e02 : (((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 0)).erase ((0 : Fin 5).succAbove 2)) = {2, 4} := by decide
  have e03 : (((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 0)).erase ((0 : Fin 5).succAbove 3)) = {2, 3} := by decide
  have e12 : (((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 1)).erase ((0 : Fin 5).succAbove 2)) = {1, 4} := by decide
  have e13 : (((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 1)).erase ((0 : Fin 5).succAbove 3)) = {1, 3} := by decide
  have e23 : (((Finset.univ.erase (0 : Fin 5)).erase ((0 : Fin 5).succAbove 2)).erase ((0 : Fin 5).succAbove 3)) = {1, 2} := by decide
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.lt_irrefl, show (0 : ℕ) < 1 by omega, show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 3 by omega,
    show (1 : ℕ) < 2 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    show ¬ (1 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 1 by omega,
    show ¬ (3 : ℕ) < 0 by omega, show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 2 by omega,
    ite_true, ite_false, e01, e02, e03, e12, e13, e23,
    Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide,
    show (2 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide,
    not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Nform_2 [CharZero E] (s : Fin 4 → Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Nform s 2) =
      s 0 1 * (w 3 * w 4) + s 0 2 * (w 1 * w 4) + s 0 3 * (w 1 * w 3) +
      s 1 2 * (w 0 * w 4) + s 1 3 * (w 0 * w 3) + s 2 3 * (w 0 * w 1) := by
  have h1 : MvPolynomial.eval w (Nform s 2) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if a < b then
          s a b * ∏ l ∈ ((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove a)).erase ((2 : Fin 5).succAbove b), w l
        else 0 := by
    rw [Nform, map_sum]
    symm
    refine Finset.sum_bij (fun n _ ↦ (2 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 2 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 2 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun a _ ↦ ?_)
    rw [map_sum]
    refine Finset.sum_bij (fun n _ ↦ (2 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 2 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun k hk ↦ ⟨dIdx 2 k, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hk).1⟩)
      (fun b _ ↦ ?_)
    by_cases hab : a < b
    · have hab' : (2 : Fin 5).succAbove a < (2 : Fin 5).succAbove b :=
        Fin.succAbove_lt_succAbove_iff.mpr hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, ite_eq_left_iff.mpr fun h ↦ absurd hab' h,
        map_mul, eval_C, map_prod, dIdx_succAbove, dIdx_succAbove]
      simp [eval_X]
    · have hab' : ¬ (2 : Fin 5).succAbove a < (2 : Fin 5).succAbove b := fun h ↦
        hab (Fin.succAbove_lt_succAbove_iff.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, ite_eq_right_iff.mpr fun h ↦ absurd h hab', map_zero]
  rw [h1]
  simp only [Fin.sum_univ_four]
  have e01 : (((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 0)).erase ((2 : Fin 5).succAbove 1)) = {3, 4} := by decide
  have e02 : (((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 0)).erase ((2 : Fin 5).succAbove 2)) = {1, 4} := by decide
  have e03 : (((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 0)).erase ((2 : Fin 5).succAbove 3)) = {1, 3} := by decide
  have e12 : (((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 1)).erase ((2 : Fin 5).succAbove 2)) = {0, 4} := by decide
  have e13 : (((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 1)).erase ((2 : Fin 5).succAbove 3)) = {0, 3} := by decide
  have e23 : (((Finset.univ.erase (2 : Fin 5)).erase ((2 : Fin 5).succAbove 2)).erase ((2 : Fin 5).succAbove 3)) = {0, 1} := by decide
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.lt_irrefl, show (0 : ℕ) < 1 by omega, show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 3 by omega,
    show (1 : ℕ) < 2 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    show ¬ (1 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 1 by omega,
    show ¬ (3 : ℕ) < 0 by omega, show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 2 by omega,
    ite_true, ite_false, e01, e02, e03, e12, e13, e23,
    Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 3 by decide, show (0 : Fin 5) ≠ 4 by decide,
    show (1 : Fin 5) ≠ 3 by decide, show (1 : Fin 5) ≠ 4 by decide, show (3 : Fin 5) ≠ 4 by decide,
    not_false_eq_true]
  ring

omit [CharZero E] in
private theorem eval_Nform_4 [CharZero E] (s : Fin 4 → Fin 4 → E) (w : Fin 5 → E) :
    MvPolynomial.eval w (Nform s 4) =
      s 0 1 * (w 2 * w 3) + s 0 2 * (w 1 * w 3) + s 0 3 * (w 1 * w 2) +
      s 1 2 * (w 0 * w 3) + s 1 3 * (w 0 * w 2) + s 2 3 * (w 0 * w 1) := by
  have h1 : MvPolynomial.eval w (Nform s 4) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        if a < b then
          s a b * ∏ l ∈ ((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove a)).erase ((4 : Fin 5).succAbove b), w l
        else 0 := by
    rw [Nform, map_sum]
    symm
    refine Finset.sum_bij (fun n _ ↦ (4 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 4 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨dIdx 4 j, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hj).1⟩)
      (fun a _ ↦ ?_)
    rw [map_sum]
    refine Finset.sum_bij (fun n _ ↦ (4 : Fin 5).succAbove n)
      (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 4 n, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun k hk ↦ ⟨dIdx 4 k, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hk).1⟩)
      (fun b _ ↦ ?_)
    by_cases hab : a < b
    · have hab' : (4 : Fin 5).succAbove a < (4 : Fin 5).succAbove b :=
        Fin.succAbove_lt_succAbove_iff.mpr hab
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hab h, ite_eq_left_iff.mpr fun h ↦ absurd hab' h,
        map_mul, eval_C, map_prod, dIdx_succAbove, dIdx_succAbove]
      simp [eval_X]
    · have hab' : ¬ (4 : Fin 5).succAbove a < (4 : Fin 5).succAbove b := fun h ↦
        hab (Fin.succAbove_lt_succAbove_iff.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab, ite_eq_right_iff.mpr fun h ↦ absurd h hab', map_zero]
  rw [h1]
  simp only [Fin.sum_univ_four]
  have e01 : (((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 0)).erase ((4 : Fin 5).succAbove 1)) = {2, 3} := by decide
  have e02 : (((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 0)).erase ((4 : Fin 5).succAbove 2)) = {1, 3} := by decide
  have e03 : (((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 0)).erase ((4 : Fin 5).succAbove 3)) = {1, 2} := by decide
  have e12 : (((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 1)).erase ((4 : Fin 5).succAbove 2)) = {0, 3} := by decide
  have e13 : (((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 1)).erase ((4 : Fin 5).succAbove 3)) = {0, 2} := by decide
  have e23 : (((Finset.univ.erase (4 : Fin 5)).erase ((4 : Fin 5).succAbove 2)).erase ((4 : Fin 5).succAbove 3)) = {0, 1} := by decide
  simp only [Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    Nat.lt_irrefl, show (0 : ℕ) < 1 by omega, show (0 : ℕ) < 2 by omega, show (0 : ℕ) < 3 by omega,
    show (1 : ℕ) < 2 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    show ¬ (1 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 0 by omega, show ¬ (2 : ℕ) < 1 by omega,
    show ¬ (3 : ℕ) < 0 by omega, show ¬ (3 : ℕ) < 1 by omega, show ¬ (3 : ℕ) < 2 by omega,
    ite_true, ite_false, e01, e02, e03, e12, e13, e23,
    Finset.prod_insert, Finset.mem_singleton, Finset.prod_singleton,
    show (0 : Fin 5) ≠ 1 by decide, show (0 : Fin 5) ≠ 2 by decide, show (0 : Fin 5) ≠ 3 by decide,
    show (1 : Fin 5) ≠ 2 by decide, show (1 : Fin 5) ≠ 3 by decide, show (2 : Fin 5) ≠ 3 by decide,
    not_false_eq_true]
  ring

private theorem kill_s_indep {r : Fin 4 → E} {s : Fin 4 → Fin 4 → E}
    (hr : ∃ n : Fin 4, r n ≠ 0)
    (hsymm : ∀ a b, s a b = s b a) (hdiag : ∀ a, s a a = 0)
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      MvPolynomial.eval w (Nform s i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Nform s j) * MvPolynomial.eval w (Dform r i)) :
    ∀ a b : Fin 4, s a b = 0 := by
  let L : Fin 5 → MvPolynomial (Fin 5) E := fun i ↦
    ∑ j ∈ Finset.univ.erase i, C (r (dIdx i j)) * X j
  let Q : Fin 5 → MvPolynomial (Fin 5) E := fun i ↦
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      if j < k then C (s (dIdx i j) (dIdx i k)) * X j * X k else 0
  have hQL : ∀ i j : Fin 5, Q i * L j = Q j * L i := by
    intro i j
    let prodX : MvPolynomial (Fin 5) E := ∏ k : Fin 5, X k
    have hprod_ne : prodX ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k
    have hzero : prodX * (Q i * L j - Q j * L i) = 0 := by
      by_contra hne
      obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
      have hz_all : ∀ k : Fin 5, z k ≠ 0 := by
        intro k hzk
        apply hz
        simp only [map_mul, prodX, map_prod, eval_X]
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hzk, zero_mul]
      let w : Fin 5 → E := fun k ↦ (z k)⁻¹
      have hprod_ne_w : ∀ t : Finset (Fin 5), (∏ k ∈ t, w k) ≠ 0 := fun t ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (hz_all k)
      have hD : ∀ m : Fin 5, MvPolynomial.eval w (Dform r m) =
          (∏ k ∈ Finset.univ.erase m, w k) * MvPolynomial.eval z (L m) := by
        intro m
        simp only [Dform, L, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hfac : ∏ l ∈ Finset.univ.erase m, w l =
            w k * ∏ l ∈ (Finset.univ.erase m).erase k, w l :=
          (Finset.mul_prod_erase _ _ hk).symm
        rw [hfac]
        have hwkz : w k * z k = 1 := inv_mul_cancel₀ (hz_all k)
        calc r (dIdx m k) * ∏ l ∈ (Finset.univ.erase m).erase k, w l
            = r (dIdx m k) * (w k * z k) * ∏ l ∈ (Finset.univ.erase m).erase k, w l := by
              rw [hwkz, mul_one]
          _ = w k * (∏ l ∈ (Finset.univ.erase m).erase k, w l) * (r (dIdx m k) * z k) := by ring
      have hN : ∀ m : Fin 5, MvPolynomial.eval w (Nform s m) =
          (∏ k ∈ Finset.univ.erase m, w k) * MvPolynomial.eval z (Q m) := by
        intro m
        simp only [Nform, Q, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        split_ifs with hab
        · simp only [map_mul, eval_C, map_prod, eval_X]
          have hb' : b ∈ (Finset.univ.erase m).erase a := Finset.mem_erase.mpr ⟨ne_of_gt hab, hb⟩
          have hfac : ∏ l ∈ Finset.univ.erase m, w l =
              w a * (w b * ∏ l ∈ ((Finset.univ.erase m).erase a).erase b, w l) := by
            rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb']
          rw [hfac]
          have hwa : w a * z a = 1 := inv_mul_cancel₀ (hz_all a)
          have hwb : w b * z b = 1 := inv_mul_cancel₀ (hz_all b)
          calc s (dIdx m a) (dIdx m b) * ∏ l ∈ ((Finset.univ.erase m).erase a).erase b, w l
              = s (dIdx m a) (dIdx m b) * (w a * z a) * (w b * z b) *
                  ∏ l ∈ ((Finset.univ.erase m).erase a).erase b, w l := by
                rw [hwa, hwb, mul_one, mul_one]
            _ = w a * (w b * ∏ l ∈ ((Finset.univ.erase m).erase a).erase b, w l) *
                  (s (dIdx m a) (dIdx m b) * z a * z b) := by ring
        · simp
      have hcr := hcross i j w
      rw [hN i, hD j, hN j, hD i] at hcr
      have hpi : (∏ k ∈ Finset.univ.erase i, w k) * (∏ k ∈ Finset.univ.erase j, w k) ≠ 0 :=
        mul_ne_zero (hprod_ne_w _) (hprod_ne_w _)
      have heq : MvPolynomial.eval z (Q i) * MvPolynomial.eval z (L j) =
          MvPolynomial.eval z (Q j) * MvPolynomial.eval z (L i) := by
        have hfac : ((∏ k ∈ Finset.univ.erase i, w k) * (∏ k ∈ Finset.univ.erase j, w k)) *
            (MvPolynomial.eval z (Q i) * MvPolynomial.eval z (L j) -
              MvPolynomial.eval z (Q j) * MvPolynomial.eval z (L i)) = 0 := by
          linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpi)
      exact hz (by simp [map_mul, map_sub, heq])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hprod_ne)
  have hL_deg : ∀ i : Fin 5, (L i).totalDegree ≤ 1 := fun i ↦
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X]))
  have hL_coeff : ∀ i j : Fin 5, (L i).coeff (Finsupp.single j 1) =
      if j = i then 0 else r (dIdx i j) := by
    intro i j
    simp only [L, coeff_sum, coeff_C_mul, coeff_X]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
        hkj (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkj] at this)
      simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
          hkj (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkj] at this)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
  obtain ⟨n₀, hn₀⟩ := hr
  have hL_ne : ∀ i : Fin 5, L i ≠ 0 := by
    intro i h0
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single (i.succAbove n₀) 1)) h0
    rw [hL_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne i n₀)),
      dIdx_succAbove, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact hn₀ h1
  have hL_prime : ∀ i : Fin 5, Prime (L i) := by
    intro i
    refine prime_of_totalDegree_le_one (hL_deg i) (y := i.succAbove n₀) ?_
    rw [hL_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne i n₀)), dIdx_succAbove]
    exact hn₀
  let j₀ : Fin 5 := (0 : Fin 5).succAbove n₀
  have hj₀ne : j₀ ≠ 0 := Fin.succAbove_ne 0 n₀
  have hnot_dvd : ¬ L 0 ∣ L j₀ := by
    intro hdvd
    obtain ⟨c, hc0, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hL_prime 0) (hL_deg 0) (hL_deg j₀)
      (hL_ne j₀) hdvd
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single j₀ 1)) hc
    rw [hL_coeff j₀ j₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_C_mul,
      hL_coeff 0 j₀, ite_eq_right_iff.mpr fun h ↦ absurd h hj₀ne, dIdx_succAbove] at h1
    exact (mul_ne_zero hc0 hn₀) h1.symm
  have hdvd0 : L 0 ∣ Q 0 :=
    ((hL_prime 0).dvd_or_dvd ⟨Q j₀, by rw [hQL 0 j₀, mul_comm]⟩).resolve_right hnot_dvd
  obtain ⟨Kpoly, hK0⟩ := hdvd0
  have hK_all : ∀ i : Fin 5, Q i = Kpoly * L i := fun i ↦
    mul_right_cancel₀ (hL_ne 0) (by rw [← hQL 0 i, hK0]; ring)
  have hK_deg : ∀ i : Fin 5, Kpoly.degreeOf i = 0 := by
    intro i
    have hQi_deg : (Q i).degreeOf i = 0 := by
      refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le i _ _).trans (Finset.sup_le fun j hj ↦ ?_))
      refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k hk ↦ ?_)
      split_ifs
      · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have h1 : (C (s (dIdx i j) (dIdx i k)) * X j : MvPolynomial (Fin 5) E).degreeOf i = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans (by simp [degreeOf_C, degreeOf_X, hji.symm]))
        exact (degreeOf_mul_le i _ _).trans (by simp [h1, degreeOf_X, hki.symm])
      · simp
    have hLi_deg : (L i).degreeOf i = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_sum_le i _ _).trans (Finset.sup_le fun j hj ↦
        (degreeOf_mul_le i _ _).trans (by simp [degreeOf_C, degreeOf_X, (Finset.mem_erase.mp hj).1.symm])))
    by_cases hK0' : Kpoly = 0
    · simp [hK0']
    · have hm := degreeOf_mul_eq (p := Kpoly) (q := L i) hK0' (hL_ne i) (n := i)
      rw [← hK_all i, hQi_deg, hLi_deg] at hm
      omega
  have hK_const : Kpoly = C (Kpoly.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · subst hd; simp
    · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]
      by_contra hne
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : d i ≤ Kpoly.degreeOf i := monomial_le_degreeOf i (mem_support_iff.mpr hne)
      rw [hK_deg i] at hle; omega
  have hK_zero : Kpoly.coeff 0 = 0 := by
    have hQ0_lin : (Q 0).coeff (Finsupp.single j₀ 1) = 0 := by
      simp only [Q, coeff_sum]
      refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs
      · rw [mul_assoc, coeff_C_mul]
        have hmon : (X j * X k : MvPolynomial (Fin 5) E) =
            monomial (Finsupp.single j 1 + Finsupp.single k 1) 1 := by
          rw [X, X, monomial_mul_monomial, mul_one]
        rw [hmon, coeff_monomial]
        have hne : Finsupp.single j (1 : ℕ) + Finsupp.single k 1 ≠ Finsupp.single j₀ 1 := by
          intro heq
          have hsum := congrArg (fun f : Fin 5 →₀ ℕ ↦ f.sum fun _ e ↦ e) heq
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
            Finsupp.sum_single_index rfl] at hsum
          omega
        simp [hne]
      · simp
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single j₀ 1)) (hK_all 0)
    rw [hQ0_lin, hK_const, coeff_C_mul, hL_coeff 0 j₀,
      ite_eq_right_iff.mpr fun h ↦ absurd h hj₀ne, dIdx_succAbove] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hn₀
  have hQ0_zero : Q 0 = 0 := by rw [hK_all 0, hK_const, hK_zero, map_zero, zero_mul]
  have hlt_zero : ∀ a b : Fin 4, a < b → s a b = 0 := by
    intro a b hlt
    let ja := (0 : Fin 5).succAbove a
    let jb := (0 : Fin 5).succAbove b
    have hja0 : ja ≠ 0 := Fin.succAbove_ne 0 a
    have hjb0 : jb ≠ 0 := Fin.succAbove_ne 0 b
    have hjab : ja < jb := Fin.succAbove_lt_succAbove_iff.mpr hlt
    have hcoeff : (Q 0).coeff (Finsupp.single ja 1 + Finsupp.single jb 1) = s a b := by
      simp only [Q, coeff_sum]
      rw [Finset.sum_eq_single ja]
      · rw [Finset.sum_eq_single jb]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjab h, mul_assoc, coeff_C_mul]
          have hmon : (X ja * X jb : MvPolynomial (Fin 5) E) =
              monomial (Finsupp.single ja 1 + Finsupp.single jb 1) 1 := by
            rw [X, X, monomial_mul_monomial, mul_one]
          rw [hmon, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
            dIdx_succAbove, dIdx_succAbove]
        · intro k _ hkb
          split_ifs
          · rw [mul_assoc, coeff_C_mul]
            have hmon : (X ja * X k : MvPolynomial (Fin 5) E) =
                monomial (Finsupp.single ja 1 + Finsupp.single k 1) 1 := by
              rw [X, X, monomial_mul_monomial, mul_one]
            rw [hmon, coeff_monomial]
            have hne : Finsupp.single ja (1 : ℕ) + Finsupp.single k 1 ≠
                Finsupp.single ja 1 + Finsupp.single jb 1 := fun heq ↦ by
              have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f jb) heq
              simp [ne_of_lt hjab, Ne.symm hkb] at this
            simp [hne]
          · simp
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hjb0, Finset.mem_univ jb⟩) h
      · intro j _ hjja
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hjk
        · rw [mul_assoc, coeff_C_mul]
          have hmon : (X j * X k : MvPolynomial (Fin 5) E) =
              monomial (Finsupp.single j 1 + Finsupp.single k 1) 1 := by
            rw [X, X, monomial_mul_monomial, mul_one]
          rw [hmon, coeff_monomial]
          have hne : Finsupp.single j (1 : ℕ) + Finsupp.single k 1 ≠
              Finsupp.single ja 1 + Finsupp.single jb 1 := fun heq ↦ by
            have h1 := congrArg (fun f : Fin 5 →₀ ℕ ↦ f ja) heq
            by_cases hkj : k = ja
            · subst hkj
              have h3 := congrArg (fun f : Fin 5 →₀ ℕ ↦ f j) heq
              have hjl : j ≠ jb := ne_of_lt (lt_trans hjk hjab)
              simp [hjja, hjl] at h3
            · simp [hjja, hkj, ne_of_lt hjab] at h1
          simp [hne]
        · simp
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hja0, Finset.mem_univ ja⟩) h
    rw [hQ0_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact hcoeff.symm
  intro a b
  by_cases hab : a = b
  · subst hab; exact hdiag a
  · rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hlt_zero a b hlt
    · rw [hsymm]; exact hlt_zero b a hgt

private theorem prop_c_indep {r c : Fin 4 → E}
    (hr : ∃ n : Fin 4, r n ≠ 0)
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      MvPolynomial.eval w (Mform c i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Mform c j) * MvPolynomial.eval w (Dform r i)) :
    ∃ lam : E, ∀ n : Fin 4, c n = lam * r n := by
  let L : Fin 5 → MvPolynomial (Fin 5) E := fun i ↦
    ∑ j ∈ Finset.univ.erase i, C (r (dIdx i j)) * X j
  let U : Fin 5 → MvPolynomial (Fin 5) E := fun i ↦
    ∑ j ∈ Finset.univ.erase i, C (c (dIdx i j)) * X j
  have hUL : ∀ i j : Fin 5, U i * L j = U j * L i := by
    intro i j
    let prodX : MvPolynomial (Fin 5) E := ∏ k : Fin 5, X k
    have hprod_ne : prodX ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ X_ne_zero k
    have hzero : prodX * (U i * L j - U j * L i) = 0 := by
      by_contra hne
      obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
      have hz_all : ∀ k : Fin 5, z k ≠ 0 := by
        intro k hzk
        apply hz
        simp only [map_mul, prodX, map_prod, eval_X]
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hzk, zero_mul]
      let w : Fin 5 → E := fun k ↦ (z k)⁻¹
      have hprod_ne_w : ∀ t : Finset (Fin 5), (∏ k ∈ t, w k) ≠ 0 := fun t ↦
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ inv_ne_zero (hz_all k)
      have hlin : ∀ (v : Fin 4 → E) (m : Fin 5),
          MvPolynomial.eval w (Dform v m) =
            (∏ k ∈ Finset.univ.erase m, w k) *
              MvPolynomial.eval z (∑ k ∈ Finset.univ.erase m, C (v (dIdx m k)) * X k) := by
        intro v m
        simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hfac : ∏ l ∈ Finset.univ.erase m, w l =
            w k * ∏ l ∈ (Finset.univ.erase m).erase k, w l :=
          (Finset.mul_prod_erase _ _ hk).symm
        rw [hfac]
        have hwkz : w k * z k = 1 := inv_mul_cancel₀ (hz_all k)
        calc v (dIdx m k) * ∏ l ∈ (Finset.univ.erase m).erase k, w l
            = v (dIdx m k) * (w k * z k) * ∏ l ∈ (Finset.univ.erase m).erase k, w l := by
              rw [hwkz, mul_one]
          _ = w k * (∏ l ∈ (Finset.univ.erase m).erase k, w l) * (v (dIdx m k) * z k) := by ring
      have hcr := hcross i j w
      have hM : ∀ m, Mform c m = Dform c m := fun _ ↦ rfl
      rw [hM i, hM j, hlin c i, hlin r j, hlin c j, hlin r i] at hcr
      have hpi : (∏ k ∈ Finset.univ.erase i, w k) * (∏ k ∈ Finset.univ.erase j, w k) ≠ 0 :=
        mul_ne_zero (hprod_ne_w _) (hprod_ne_w _)
      have heq : MvPolynomial.eval z (U i) * MvPolynomial.eval z (L j) =
          MvPolynomial.eval z (U j) * MvPolynomial.eval z (L i) := by
        have hfac : ((∏ k ∈ Finset.univ.erase i, w k) * (∏ k ∈ Finset.univ.erase j, w k)) *
            (MvPolynomial.eval z (U i) * MvPolynomial.eval z (L j) -
              MvPolynomial.eval z (U j) * MvPolynomial.eval z (L i)) = 0 := by
          linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpi)
      exact hz (by simp [map_mul, map_sub, heq])
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hprod_ne)
  have hlin_deg : ∀ (v : Fin 4 → E) (i : Fin 5),
      (∑ j ∈ Finset.univ.erase i, C (v (dIdx i j)) * X j : MvPolynomial (Fin 5) E).totalDegree ≤ 1 :=
    fun v i ↦ (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X]))
  have hlin_coeff : ∀ (v : Fin 4 → E) (i j : Fin 5),
      (∑ k ∈ Finset.univ.erase i, C (v (dIdx i k)) * X k : MvPolynomial (Fin 5) E).coeff
        (Finsupp.single j 1) = if j = i then 0 else v (dIdx i j) := by
    intro v i j
    simp only [coeff_sum, coeff_C_mul, coeff_X]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
        hkj (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkj] at this)
      simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
          hkj (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkj] at this)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
  obtain ⟨n₀, hn₀⟩ := hr
  let j₀ : Fin 5 := (0 : Fin 5).succAbove n₀
  have hj₀ne : j₀ ≠ 0 := Fin.succAbove_ne 0 n₀
  have hL_prime : Prime (L 0) := by
    refine prime_of_totalDegree_le_one (hlin_deg r 0) (y := j₀) ?_
    rw [hlin_coeff r 0 j₀, ite_eq_right_iff.mpr fun h ↦ absurd h hj₀ne, dIdx_succAbove]
    exact hn₀
  have hLj₀_ne : L j₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single (j₀.succAbove n₀) 1)) h0
    rw [hlin_coeff r j₀ _, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne j₀ n₀)),
      dIdx_succAbove, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact hn₀ h1
  have hnot_dvd : ¬ L 0 ∣ L j₀ := by
    intro hdvd
    obtain ⟨μ, hμ0, hμ⟩ := eq_C_mul_of_prime_dvd_deg_le_one hL_prime (hlin_deg r 0) (hlin_deg r j₀)
      hLj₀_ne hdvd
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single j₀ 1)) hμ
    rw [hlin_coeff r j₀ j₀, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_C_mul,
      hlin_coeff r 0 j₀, ite_eq_right_iff.mpr fun h ↦ absurd h hj₀ne, dIdx_succAbove] at h1
    exact (mul_ne_zero hμ0 hn₀) h1.symm
  have hdvd0 : L 0 ∣ U 0 :=
    (hL_prime.dvd_or_dvd ⟨U j₀, by rw [hUL 0 j₀, mul_comm]⟩).resolve_right hnot_dvd
  by_cases hU0 : U 0 = 0
  · refine ⟨0, fun n ↦ ?_⟩
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦
      p.coeff (Finsupp.single ((0 : Fin 5).succAbove n) 1)) hU0
    rw [hlin_coeff c 0 _, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne 0 n)),
      dIdx_succAbove, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    simpa using h1
  · obtain ⟨lam, _, hlam⟩ := eq_C_mul_of_prime_dvd_deg_le_one hL_prime (hlin_deg r 0) (hlin_deg c 0)
      hU0 hdvd0
    refine ⟨lam, fun n ↦ ?_⟩
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦
      p.coeff (Finsupp.single ((0 : Fin 5).succAbove n) 1)) hlam
    rw [hlin_coeff c 0 _, coeff_C_mul, hlin_coeff r 0 _,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne 0 n)), dIdx_succAbove] at h1
    exact h1

/-- Kill all `s_{nm}` in the 5-circuit case `w 0 - w 1 + w 2 - w 3 + w 4 = 0`, `r = ![ρ, -ρ, ρ, -ρ]`. -/
private theorem kill_s_C5 {r : Fin 4 → E} {s : Fin 4 → Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![ρ, -ρ, ρ, -ρ])
    (hsymm : ∀ a b, s a b = s b a) (hdiag : ∀ a, s a a = 0)
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 0 - w 1 + w 2 - w 3 + w 4 = 0 →
      MvPolynomial.eval w (Nform s i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Nform s j) * MvPolynomial.eval w (Dform r i)) :
    ∀ a b : Fin 4, s a b = 0 := by
  have hpair : ∀ (a b : Fin 5) (w : Fin 5 → E),
      a ≠ 0 → b ≠ 0 → a ≠ b → w a = 0 → w b = 0 →
      w 0 - w 1 + w 2 - w 3 + w 4 = 0 →
      (∀ l : Fin 5, l ≠ a → l ≠ b → w l ≠ 0) →
      s (dIdx 0 a) (dIdx 0 b) = 0 := by
    intro a b w ha0 hb0 hab hwa hwb hsum hwne
    have hcr := hcross 0 a w hsum
    rw [eval_Dform_two_zeros r ha0 hb0 hab w hwa hwb, mul_zero,
      eval_Nform_two_zeros hsymm ha0 hb0 hab w hwa hwb,
      eval_Dform_one_zero r (Ne.symm hab) w hwb] at hcr
    have hrne : r (dIdx a b) ≠ 0 := by
      rw [hr]; generalize dIdx a b = n
      fin_cases n <;> simp [hρ]
    have hp1 : (∏ l ∈ ((Finset.univ.erase (0 : Fin 5)).erase a).erase b, w l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        hwne l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
    have hp2 : (∏ l ∈ (Finset.univ.erase a).erase b, w l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦
        hwne l (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (Finset.mem_erase.mp hl).1
    have hfac : s (dIdx 0 a) (dIdx 0 b) *
        ((∏ l ∈ ((Finset.univ.erase (0 : Fin 5)).erase a).erase b, w l) *
          (r (dIdx a b) * ∏ l ∈ (Finset.univ.erase a).erase b, w l)) = 0 := by
      linear_combination hcr
    exact (mul_eq_zero.mp hfac).resolve_right (mul_ne_zero hp1 (mul_ne_zero hrne hp2))
  have hs01 : s 0 1 = 0 := by
    have := hpair 1 2 ![1, 0, 0, 2, 1] (by decide) (by decide) (by decide) rfl rfl (by norm_num)
      (fun l h1 h2 ↦ by fin_cases l <;> simp only [] <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num)
    simpa [dIdx] using this
  have hs02 : s 0 2 = 0 := by
    have := hpair 1 3 ![1, 0, 1, 0, -2] (by decide) (by decide) (by decide) rfl rfl (by norm_num)
      (fun l h1 h2 ↦ by fin_cases l <;> simp only [] <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num)
    simpa [dIdx] using this
  have hs03 : s 0 3 = 0 := by
    have := hpair 1 4 ![1, 0, 1, 2, 0] (by decide) (by decide) (by decide) rfl rfl (by norm_num)
      (fun l h1 h2 ↦ by fin_cases l <;> simp only [] <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num)
    simpa [dIdx] using this
  have hs12 : s 1 2 = 0 := by
    have := hpair 2 3 ![2, 1, 0, 0, -1] (by decide) (by decide) (by decide) rfl rfl (by norm_num)
      (fun l h1 h2 ↦ by fin_cases l <;> simp only [] <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num)
    simpa [dIdx] using this
  have hs13 : s 1 3 = 0 := by
    have := hpair 2 4 ![1, 2, 0, -1, 0] (by decide) (by decide) (by decide) rfl rfl (by norm_num)
      (fun l h1 h2 ↦ by fin_cases l <;> simp only [] <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num)
    simpa [dIdx] using this
  have hs23 : s 2 3 = 0 := by
    have := hpair 3 4 ![1, 2, 1, 0, 0] (by decide) (by decide) (by decide) rfl rfl (by norm_num)
      (fun l h1 h2 ↦ by fin_cases l <;> simp only [] <;> first | exact absurd rfl h1 | exact absurd rfl h2 | norm_num)
    simpa [dIdx] using this
  intro a b
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    (first | exact hdiag _ | exact hs01 | exact hs02 | exact hs03 | exact hs12 | exact hs13 | exact hs23
           | (rw [hsymm]; first | exact hs01 | exact hs02 | exact hs03 | exact hs12 | exact hs13 | exact hs23))

private theorem prop_c_C5 {r c : Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![ρ, -ρ, ρ, -ρ])
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 0 - w 1 + w 2 - w 3 + w 4 = 0 →
      MvPolynomial.eval w (Mform c i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Mform c j) * MvPolynomial.eval w (Dform r i)) :
    ∃ lam : E, ∀ n : Fin 4, c n = lam * r n := by
  subst hr
  let lam : E := c 0 / ρ
  let c' : Fin 4 → E := fun n ↦ c n - lam * (![ρ, -ρ, ρ, -ρ] : Fin 4 → E) n
  have hc'0 : c' 0 = 0 := by simp [c', lam, div_mul_cancel₀ _ hρ]
  have hcr' : ∀ (w : Fin 5 → E), w 0 = 0 → w 0 - w 1 + w 2 - w 3 + w 4 = 0 →
      w 2 ≠ 0 → w 3 ≠ 0 → w 4 ≠ 0 → MvPolynomial.eval w (Mform c' 0) = 0 := by
    intro w hw0 hsum hw2 hw3 hw4
    have hcr := hcross 0 1 w hsum
    have hMsub : ∀ i, MvPolynomial.eval w (Mform c' i) =
        MvPolynomial.eval w (Mform c i) - lam * MvPolynomial.eval w (Dform ![ρ, -ρ, ρ, -ρ] i) := by
      intro i
      simp only [Mform, Dform, c', map_sum, map_mul, eval_C, map_prod, eval_X, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hcr01 : MvPolynomial.eval w (Mform c' 0) * MvPolynomial.eval w (Dform ![ρ, -ρ, ρ, -ρ] 1) =
        MvPolynomial.eval w (Mform c' 1) * MvPolynomial.eval w (Dform ![ρ, -ρ, ρ, -ρ] 0) := by
      rw [hMsub 0, hMsub 1]; linear_combination hcr
    rw [eval_Mform_one_zero c' (by decide : (0 : Fin 5) ≠ 1) w hw0,
      eval_Dform_one_zero ![ρ, -ρ, ρ, -ρ] (by decide : (0 : Fin 5) ≠ 1) w hw0] at hcr01
    have hd : dIdx 1 0 = 0 := rfl
    rw [hd, hc'0, zero_mul, zero_mul] at hcr01
    simp only [Matrix.cons_val_zero] at hcr01
    have e0 : ((Finset.univ.erase (1 : Fin 5)).erase 0) = {2, 3, 4} := by decide
    rw [e0] at hcr01
    have hprod_ne : (∏ l ∈ ({2, 3, 4} : Finset (Fin 5)), w l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl <;> assumption
    exact (mul_eq_zero.mp hcr01).resolve_right (mul_ne_zero hρ hprod_ne)
  have h1 := hcr' ![0, 1, 1, 1, 1] rfl (by norm_num) one_ne_zero one_ne_zero one_ne_zero
  have h2 := hcr' ![0, 1, 1, 2, 2] rfl (by norm_num) one_ne_zero (by norm_num) (by norm_num)
  have h3 := hcr' ![0, 3, 2, 1, 2] rfl (by norm_num) (by norm_num) one_ne_zero (by norm_num)
  have hM0 : ∀ w, MvPolynomial.eval w (Mform c' 0) =
      c' 0 * (w 2 * w 3 * w 4) + c' 1 * (w 1 * w 3 * w 4) +
      c' 2 * (w 1 * w 2 * w 4) + c' 3 * (w 1 * w 2 * w 3) := eval_Dform_0 c'
  rw [hM0] at h1 h2 h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hc'0, zero_mul, zero_add] at h1 h2 h3
  have hc'1 : c' 1 = 0 := by
    have : (2 : E) * c' 1 = 0 := by linear_combination h2 - 2 * h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hc'2 : c' 2 = 0 := by
    have : (6 : E) * c' 2 = 0 := by linear_combination h3 - 6 * h1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hc'3 : c' 3 = 0 := by linear_combination h1 - hc'1 - hc'2
  refine ⟨lam, fun n ↦ ?_⟩
  have h0 : c' n = 0 := by fin_cases n <;> assumption
  exact sub_eq_zero.mp h0

private theorem kill_s_C012 {r : Fin 4 → E} {s : Fin 4 → Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![ρ, -ρ, 0, 0])
    (hsymm : ∀ a b, s a b = s b a) (hdiag : ∀ a, s a a = 0)
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 0 - w 1 + w 2 = 0 →
      MvPolynomial.eval w (Nform s i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Nform s j) * MvPolynomial.eval w (Dform r i)) :
    ∀ a b : Fin 4, s a b = 0 := by
  subst hr
  have h03 : ∀ w : Fin 5 → E, w 0 - w 1 + w 2 = 0 → w 3 = 0 → w 2 ≠ 0 → w 4 ≠ 0 →
      MvPolynomial.eval w (Nform s 0) = 0 := by
    intro w hsum hw3 hw2 hw4
    have hcr := hcross 0 3 w hsum
    rw [eval_Dform_0, eval_Dform_3, hw3] at hcr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcr
    have hD0 : ρ * (w 2 * 0 * w 4) + -ρ * (w 1 * 0 * w 4) + 0 * (w 1 * w 2 * w 4) + 0 * (w 1 * w 2 * 0) = 0 := by ring
    have hD3 : ρ * (w 1 * w 2 * w 4) + -ρ * (w 0 * w 2 * w 4) + 0 * (w 0 * w 1 * w 4) + 0 * (w 0 * w 1 * w 2) =
        ρ * w 2 * w 2 * w 4 := by
      have hw1 : w 1 - w 0 = w 2 := by linear_combination -hsum
      calc ρ * (w 1 * w 2 * w 4) + -ρ * (w 0 * w 2 * w 4) + 0 * (w 0 * w 1 * w 4) + 0 * (w 0 * w 1 * w 2)
          = ρ * (w 1 - w 0) * w 2 * w 4 := by ring
        _ = ρ * w 2 * w 2 * w 4 := by rw [hw1]
    rw [hD0, mul_zero, hD3] at hcr
    exact (mul_eq_zero.mp hcr).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hw2) hw2) hw4)
  have h04 : ∀ w : Fin 5 → E, w 0 - w 1 + w 2 = 0 → w 4 = 0 → w 2 ≠ 0 → w 3 ≠ 0 →
      MvPolynomial.eval w (Nform s 0) = 0 := by
    intro w hsum hw4 hw2 hw3
    have hcr := hcross 0 4 w hsum
    rw [eval_Dform_0, eval_Dform_4, hw4] at hcr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcr
    have hD0 : ρ * (w 2 * w 3 * 0) + -ρ * (w 1 * w 3 * 0) + 0 * (w 1 * w 2 * 0) + 0 * (w 1 * w 2 * w 3) = 0 := by ring
    have hD4 : ρ * (w 1 * w 2 * w 3) + -ρ * (w 0 * w 2 * w 3) + 0 * (w 0 * w 1 * w 3) + 0 * (w 0 * w 1 * w 2) =
        ρ * w 2 * w 2 * w 3 := by
      have hw1 : w 1 - w 0 = w 2 := by linear_combination -hsum
      calc ρ * (w 1 * w 2 * w 3) + -ρ * (w 0 * w 2 * w 3) + 0 * (w 0 * w 1 * w 3) + 0 * (w 0 * w 1 * w 2)
          = ρ * (w 1 - w 0) * w 2 * w 3 := by ring
        _ = ρ * w 2 * w 2 * w 3 := by rw [hw1]
    rw [hD0, mul_zero, hD4] at hcr
    exact (mul_eq_zero.mp hcr).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hw2) hw2) hw3)
  have p1 := h03 ![1, 2, 1, 0, 1] (by norm_num) rfl one_ne_zero one_ne_zero
  have p2 := h03 ![1, 2, 1, 0, 2] (by norm_num) rfl one_ne_zero (by norm_num)
  have p3 := h03 ![2, 3, 1, 0, 1] (by norm_num) rfl one_ne_zero one_ne_zero
  rw [eval_Nform_0] at p1 p2 p3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p1 p2 p3
  have hs23 : s 2 3 = 0 := by
    have : (2 : E) * s 2 3 = 0 := by linear_combination 2 * p1 - p2
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hs12 : s 1 2 = 0 := by linear_combination p3 - p1 - hs23
  have hs02 : s 0 2 = 0 := by linear_combination p1 - 2 * hs12 - 2 * hs23
  have q1 := h04 ![1, 2, 1, 1, 0] (by norm_num) rfl one_ne_zero one_ne_zero
  have q2 := h04 ![2, 3, 1, 1, 0] (by norm_num) rfl one_ne_zero one_ne_zero
  rw [eval_Nform_0] at q1 q2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs23] at q1 q2
  have hs13 : s 1 3 = 0 := by linear_combination q2 - q1
  have hs03 : s 0 3 = 0 := by linear_combination q1 - 2 * hs13
  have hlast := hcross 0 2 ![1, 2, 1, 1, 1] (by norm_num)
  rw [eval_Nform_0, eval_Nform_2, eval_Dform_0, eval_Dform_2] at hlast
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hs02, hs03, hs12, hs13, hs23] at hlast
  have hs01 : s 0 1 = 0 := by
    have : (2 : E) * ρ * s 0 1 = 0 := by linear_combination hlast
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  intro a b
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    (first | exact hdiag _ | exact hs01 | exact hs02 | exact hs03 | exact hs12 | exact hs13 | exact hs23
           | (rw [hsymm]; first | exact hs01 | exact hs02 | exact hs03 | exact hs12 | exact hs13 | exact hs23))

private theorem prop_c_C012 {r c : Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![ρ, -ρ, 0, 0])
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 0 - w 1 + w 2 = 0 →
      MvPolynomial.eval w (Mform c i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Mform c j) * MvPolynomial.eval w (Dform r i)) :
    ∃ lam : E, ∀ n : Fin 4, c n = lam * r n := by
  subst hr
  have h1 := hcross 0 3 ![1, 2, 1, 0, 1] (by norm_num)
  have h2 := hcross 0 4 ![1, 2, 1, 1, 0] (by norm_num)
  have h3 := hcross 0 2 ![1, 2, 1, 1, 1] (by norm_num)
  have hM0 : ∀ w, MvPolynomial.eval w (Mform c 0) =
      c 0 * (w 2 * w 3 * w 4) + c 1 * (w 1 * w 3 * w 4) +
      c 2 * (w 1 * w 2 * w 4) + c 3 * (w 1 * w 2 * w 3) := eval_Dform_0 c
  have hM2 : ∀ w, MvPolynomial.eval w (Mform c 2) =
      c 0 * (w 1 * w 3 * w 4) + c 1 * (w 0 * w 3 * w 4) +
      c 2 * (w 0 * w 1 * w 4) + c 3 * (w 0 * w 1 * w 3) := eval_Dform_2 c
  rw [hM0, eval_Dform_0, eval_Dform_3] at h1
  rw [hM0, eval_Dform_0, eval_Dform_4] at h2
  rw [hM0, hM2, eval_Dform_0, eval_Dform_2] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
  have hc2 : c 2 = 0 := by
    have : (2 : E) * ρ * c 2 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  have hc3 : c 3 = 0 := by
    have : (2 : E) * ρ * c 3 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  have hc01 : c 0 + c 1 = 0 := by
    have : (3 : E) * ρ * (c 0 + c 1) = 0 := by linear_combination h3 - 4 * ρ * hc2 - 4 * ρ * hc3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  refine ⟨c 0 / ρ, fun n ↦ ?_⟩
  fin_cases n
  · simp [div_mul_cancel₀ _ hρ]
  · have : c 1 = -c 0 := by linear_combination hc01
    simp [this]; field_simp [hρ]
  · simp [hc2]
  · simp [hc3]

private theorem kill_s_C123 {r : Fin 4 → E} {s : Fin 4 → Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![0, ρ, -ρ, 0])
    (hsymm : ∀ a b, s a b = s b a) (hdiag : ∀ a, s a a = 0)
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 1 - w 2 + w 3 = 0 →
      MvPolynomial.eval w (Nform s i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Nform s j) * MvPolynomial.eval w (Dform r i)) :
    ∀ a b : Fin 4, s a b = 0 := by
  subst hr
  have h04 : ∀ w : Fin 5 → E, w 1 - w 2 + w 3 = 0 → w 4 = 0 → w 0 ≠ 0 → w 3 ≠ 0 →
      MvPolynomial.eval w (Nform s 0) = 0 := by
    intro w hsum hw4 hw0 hw3
    have hcr := hcross 0 4 w hsum
    rw [eval_Dform_0, eval_Dform_4, hw4] at hcr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcr
    have hD0 : 0 * (w 2 * w 3 * 0) + ρ * (w 1 * w 3 * 0) + -ρ * (w 1 * w 2 * 0) + 0 * (w 1 * w 2 * w 3) = 0 := by ring
    have hD4 : 0 * (w 1 * w 2 * w 3) + ρ * (w 0 * w 2 * w 3) + -ρ * (w 0 * w 1 * w 3) + 0 * (w 0 * w 1 * w 2) =
        ρ * w 0 * w 3 * w 3 := by
      have hw2 : w 2 - w 1 = w 3 := by linear_combination -hsum
      calc 0 * (w 1 * w 2 * w 3) + ρ * (w 0 * w 2 * w 3) + -ρ * (w 0 * w 1 * w 3) + 0 * (w 0 * w 1 * w 2)
          = ρ * w 0 * (w 2 - w 1) * w 3 := by ring
        _ = ρ * w 0 * w 3 * w 3 := by rw [hw2]
    rw [hD0, mul_zero, hD4] at hcr
    exact (mul_eq_zero.mp hcr).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hw0) hw3) hw3)
  have h40 : ∀ w : Fin 5 → E, w 1 - w 2 + w 3 = 0 → w 0 = 0 → w 1 ≠ 0 → w 4 ≠ 0 →
      MvPolynomial.eval w (Nform s 4) = 0 := by
    intro w hsum hw0 hw1 hw4
    have hcr := hcross 4 0 w hsum
    rw [eval_Dform_0, eval_Dform_4, hw0] at hcr
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hcr
    have hD4 : 0 * (w 1 * w 2 * w 3) + ρ * (0 * w 2 * w 3) + -ρ * (0 * w 1 * w 3) + 0 * (0 * w 1 * w 2) = 0 := by ring
    have hD0 : 0 * (w 2 * w 3 * w 4) + ρ * (w 1 * w 3 * w 4) + -ρ * (w 1 * w 2 * w 4) + 0 * (w 1 * w 2 * w 3) =
        -ρ * w 1 * w 1 * w 4 := by
      have hw3 : w 3 - w 2 = -w 1 := by linear_combination hsum
      calc 0 * (w 2 * w 3 * w 4) + ρ * (w 1 * w 3 * w 4) + -ρ * (w 1 * w 2 * w 4) + 0 * (w 1 * w 2 * w 3)
          = ρ * w 1 * (w 3 - w 2) * w 4 := by ring
        _ = -ρ * w 1 * w 1 * w 4 := by rw [hw3]; ring
    rw [hD4, mul_zero, hD0] at hcr
    exact (mul_eq_zero.mp hcr).resolve_right (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hρ) hw1) hw1) hw4)
  have p1 := h04 ![1, 1, 2, 1, 0] (by norm_num) rfl one_ne_zero one_ne_zero
  have p2 := h04 ![1, 1, 3, 2, 0] (by norm_num) rfl one_ne_zero (by norm_num)
  have p3 := h04 ![1, 2, 3, 1, 0] (by norm_num) rfl one_ne_zero one_ne_zero
  rw [eval_Nform_0] at p1 p2 p3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at p1 p2 p3
  have hs03 : s 0 3 = 0 := by
    have : (-3 : E) * s 0 3 = 0 := by linear_combination 6 * p1 - 2 * p2 - p3
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hs13 : s 1 3 = 0 := by linear_combination 3 * p1 - p3 - 3 * hs03
  have hs23 : s 2 3 = 0 := by
    have : (2 : E) * s 2 3 = 0 := by linear_combination p1 - 2 * hs03 - hs13
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have q1 := h40 ![0, 1, 2, 1, 1] (by norm_num) rfl one_ne_zero one_ne_zero
  have q2 := h40 ![0, 1, 3, 2, 1] (by norm_num) rfl one_ne_zero one_ne_zero
  rw [eval_Nform_4] at q1 q2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hs03] at q1 q2
  have hs01 : s 0 1 = 0 := by
    have : (2 : E) * s 0 1 = 0 := by linear_combination q2 - 2 * q1
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  have hs02 : s 0 2 = 0 := by linear_combination q1 - 2 * hs01
  have hlast := hcross 0 4 ![1, 1, 2, 1, 1] (by norm_num)
  rw [eval_Nform_0, eval_Nform_4, eval_Dform_0, eval_Dform_4] at hlast
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hs01, hs02, hs03, hs13, hs23] at hlast
  have hs12 : s 1 2 = 0 := by
    have : (2 : E) * ρ * s 1 2 = 0 := by linear_combination hlast
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  intro a b
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    (first | exact hdiag _ | exact hs01 | exact hs02 | exact hs03 | exact hs12 | exact hs13 | exact hs23
           | (rw [hsymm]; first | exact hs01 | exact hs02 | exact hs03 | exact hs12 | exact hs13 | exact hs23))

private theorem prop_c_C123 {r c : Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![0, ρ, -ρ, 0])
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 1 - w 2 + w 3 = 0 →
      MvPolynomial.eval w (Mform c i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Mform c j) * MvPolynomial.eval w (Dform r i)) :
    ∃ lam : E, ∀ n : Fin 4, c n = lam * r n := by
  subst hr
  have h1 := hcross 0 4 ![1, 1, 2, 1, 0] (by norm_num)
  have h2 := hcross 4 0 ![0, 1, 2, 1, 1] (by norm_num)
  have h3 := hcross 0 4 ![1, 1, 2, 1, 1] (by norm_num)
  have hM0 : ∀ w, MvPolynomial.eval w (Mform c 0) =
      c 0 * (w 2 * w 3 * w 4) + c 1 * (w 1 * w 3 * w 4) +
      c 2 * (w 1 * w 2 * w 4) + c 3 * (w 1 * w 2 * w 3) := eval_Dform_0 c
  have hM4 : ∀ w, MvPolynomial.eval w (Mform c 4) =
      c 0 * (w 1 * w 2 * w 3) + c 1 * (w 0 * w 2 * w 3) +
      c 2 * (w 0 * w 1 * w 3) + c 3 * (w 0 * w 1 * w 2) := eval_Dform_4 c
  rw [hM0, eval_Dform_0, eval_Dform_4] at h1
  rw [hM4, eval_Dform_0, eval_Dform_4] at h2
  rw [hM0, hM4, eval_Dform_0, eval_Dform_4] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
  have hc3 : c 3 = 0 := by
    have : (2 : E) * ρ * c 3 = 0 := by linear_combination h1
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  have hc0 : c 0 = 0 := by
    have : (-2 : E) * ρ * c 0 = 0 := by linear_combination h2
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  have hc12 : c 1 + c 2 = 0 := by
    have : (3 : E) * ρ * (c 1 + c 2) = 0 := by linear_combination h3 - 4 * ρ * hc0 - 4 * ρ * hc3
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hρ)
  refine ⟨c 1 / ρ, fun n ↦ ?_⟩
  fin_cases n
  · simp [hc0]
  · simp [div_mul_cancel₀ _ hρ]
  · have : c 2 = -c 1 := by linear_combination hc12
    simp [this]; field_simp [hρ]
  · simp [hc3]

omit [CharZero E] in
private theorem eval_Dform_rev [CharZero E] (r : Fin 4 → E) (i : Fin 5) (w : Fin 5 → E) :
    MvPolynomial.eval w (Dform r i) =
      MvPolynomial.eval (fun k : Fin 5 ↦ w k.rev) (Dform (fun n : Fin 4 ↦ r n.rev) i.rev) := by
  simp only [Dform, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.rev_inj.mp h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact Fin.rev_inj.mp h
  · intro j hj
    refine ⟨j.rev, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (by rw [← h, Fin.rev_rev]),
      Finset.mem_univ _⟩, Fin.rev_rev j⟩
  · intro j hj
    congr 1
    · congr 1
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji | rfl
    · refine Finset.prod_bij (fun l _ ↦ l.rev) ?_ ?_ ?_ ?_
      · intro l hl
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        exact Finset.mem_erase.mpr ⟨fun h ↦ hlj (Fin.rev_inj.mp h),
          Finset.mem_erase.mpr ⟨fun h ↦ hli (Fin.rev_inj.mp h), Finset.mem_univ _⟩⟩
      · intro l₁ _ l₂ _ h; exact Fin.rev_inj.mp h
      · intro l hl
        have hlj : l ≠ j.rev := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i.rev := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        refine ⟨l.rev, Finset.mem_erase.mpr ⟨fun h ↦ hlj (by rw [← h, Fin.rev_rev]),
          Finset.mem_erase.mpr ⟨fun h ↦ hli (by rw [← h, Fin.rev_rev]), Finset.mem_univ _⟩⟩,
          Fin.rev_rev l⟩
      · intro l _; simp [Fin.rev_rev]

omit [CharZero E] in
private theorem eval_Nform_rev [CharZero E] {s : Fin 4 → Fin 4 → E} (hsymm : ∀ a b, s a b = s b a)
    (i : Fin 5) (w : Fin 5 → E) :
    MvPolynomial.eval w (Nform s i) =
      MvPolynomial.eval (fun k : Fin 5 ↦ w k.rev)
        (Nform (fun a b : Fin 4 ↦ s a.rev b.rev) i.rev) := by
  simp only [Nform, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_bij (fun k _ ↦ k.rev) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.rev_inj.mp h), Finset.mem_univ _⟩
  · intro k₁ _ k₂ _ h; exact Fin.rev_inj.mp h
  · intro k hk
    refine ⟨k.rev, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (by rw [← h, Fin.rev_rev]),
      Finset.mem_univ _⟩, Fin.rev_rev k⟩
  · intro k hk
    refine Finset.sum_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.rev_inj.mp h), Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact Fin.rev_inj.mp h
    · intro j hj
      refine ⟨j.rev, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (by rw [← h, Fin.rev_rev]),
        Finset.mem_univ _⟩, Fin.rev_rev j⟩
    · intro j hj
      have hiff : j < k ↔ k.rev < j.rev := by
        simp only [Fin.lt_def, Fin.val_rev]; omega
      by_cases hjk : j < k
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h,
          ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hjk) h]
        simp only [map_mul, eval_C, map_prod, eval_X]
        congr 1
        · rw [hsymm]
          have hki : k ≠ i := (Finset.mem_erase.mp hk).1
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hdk : (dIdx i.rev k.rev).rev = dIdx i k := by
            fin_cases i <;> fin_cases k <;> first | exact absurd rfl hki | rfl
          have hdj : (dIdx i.rev j.rev).rev = dIdx i j := by
            fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji | rfl
          rw [hdk, hdj]
        · refine Finset.prod_bij (fun l _ ↦ l.rev) ?_ ?_ ?_ ?_
          · intro l hl
            have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
            have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
            exact Finset.mem_erase.mpr ⟨fun h ↦ hlj (Fin.rev_inj.mp h),
              Finset.mem_erase.mpr ⟨fun h ↦ hlk (Fin.rev_inj.mp h),
                Finset.mem_erase.mpr ⟨fun h ↦ hli (Fin.rev_inj.mp h), Finset.mem_univ _⟩⟩⟩
          · intro l₁ _ l₂ _ h; exact Fin.rev_inj.mp h
          · intro l hl
            have hlj : l ≠ j.rev := (Finset.mem_erase.mp hl).1
            have hlk : l ≠ k.rev := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            have hli : l ≠ i.rev := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
            refine ⟨l.rev, Finset.mem_erase.mpr ⟨fun h ↦ hlk (by rw [← h, Fin.rev_rev]),
              Finset.mem_erase.mpr ⟨fun h ↦ hlj (by rw [← h, Fin.rev_rev]),
                Finset.mem_erase.mpr ⟨fun h ↦ hli (by rw [← h, Fin.rev_rev]), Finset.mem_univ _⟩⟩⟩,
              Fin.rev_rev l⟩
          · intro l _; simp [Fin.rev_rev]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk,
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) hjk, map_zero, map_zero]

private theorem kill_s_C234 {r : Fin 4 → E} {s : Fin 4 → Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![0, 0, ρ, -ρ])
    (hsymm : ∀ a b, s a b = s b a) (hdiag : ∀ a, s a a = 0)
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 2 - w 3 + w 4 = 0 →
      MvPolynomial.eval w (Nform s i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Nform s j) * MvPolynomial.eval w (Dform r i)) :
    ∀ a b : Fin 4, s a b = 0 := by
  subst hr
  have hrev_r : (fun n : Fin 4 ↦ (![0, 0, ρ, -ρ] : Fin 4 → E) n.rev) = ![-ρ, -(-ρ), 0, 0] := by
    funext n; fin_cases n <;> simp [Fin.rev]
  have hrev := kill_s_C012 (r := fun n ↦ (![0, 0, ρ, -ρ] : Fin 4 → E) n.rev)
    (s := fun a b ↦ s a.rev b.rev) (ρ := -ρ) (neg_ne_zero.mpr hρ) hrev_r
    (fun a b ↦ hsymm a.rev b.rev) (fun a ↦ hdiag a.rev) ?_
  · intro a b
    have := hrev a.rev b.rev
    simpa [Fin.rev_rev] using this
  · intro i j w hw
    let w' : Fin 5 → E := fun k ↦ w k.rev
    have hw' : w' 2 - w' 3 + w' 4 = 0 := by
      simpa [w', Fin.rev] using show w 2 - w 1 + w 0 = 0 by linear_combination hw
    have hcr := hcross i.rev j.rev w' hw'
    rw [eval_Nform_rev hsymm i.rev w', eval_Nform_rev hsymm j.rev w',
      eval_Dform_rev _ i.rev w', eval_Dform_rev _ j.rev w'] at hcr
    have hww : (fun k : Fin 5 ↦ w' k.rev) = w := by funext k; simp [w', Fin.rev_rev]
    simpa [hww, Fin.rev_rev] using hcr

private theorem prop_c_C234 {r c : Fin 4 → E} {ρ : E} (hρ : ρ ≠ 0)
    (hr : r = ![0, 0, ρ, -ρ])
    (hcross : ∀ (i j : Fin 5) (w : Fin 5 → E),
      w 2 - w 3 + w 4 = 0 →
      MvPolynomial.eval w (Mform c i) * MvPolynomial.eval w (Dform r j) =
      MvPolynomial.eval w (Mform c j) * MvPolynomial.eval w (Dform r i)) :
    ∃ lam : E, ∀ n : Fin 4, c n = lam * r n := by
  subst hr
  have hrev_r : (fun n : Fin 4 ↦ (![0, 0, ρ, -ρ] : Fin 4 → E) n.rev) = ![-ρ, -(-ρ), 0, 0] := by
    funext n; fin_cases n <;> simp [Fin.rev]
  obtain ⟨lam, hlam⟩ := prop_c_C012 (r := fun n ↦ (![0, 0, ρ, -ρ] : Fin 4 → E) n.rev)
    (c := fun n ↦ c n.rev) (ρ := -ρ) (neg_ne_zero.mpr hρ) hrev_r (by
      intro i j w hw
      let w' : Fin 5 → E := fun k ↦ w k.rev
      have hw' : w' 2 - w' 3 + w' 4 = 0 := by
        simpa [w', Fin.rev] using show w 2 - w 1 + w 0 = 0 by linear_combination hw
      have hcr := hcross i.rev j.rev w' hw'
      have hM : ∀ m, Mform c m = Dform c m := fun _ ↦ rfl
      rw [hM i.rev, hM j.rev, eval_Dform_rev c i.rev w', eval_Dform_rev c j.rev w',
        eval_Dform_rev _ i.rev w', eval_Dform_rev _ j.rev w'] at hcr
      have hww : (fun k : Fin 5 ↦ w' k.rev) = w := by funext k; simp [w', Fin.rev_rev]
      have hM' : ∀ m, Mform (fun n ↦ c n.rev) m = Dform (fun n ↦ c n.rev) m := fun _ ↦ rfl
      rw [hM' i, hM' j]
      simpa [hww, Fin.rev_rev] using hcr)
  refine ⟨lam, fun n ↦ ?_⟩
  have := hlam n.rev
  simpa [Fin.rev_rev] using this

end ReciprocalAlgebra

section UFDPoleRemoval

/-- In any UFD, a fraction `u / v` (`v ≠ 0`) can be written in lowest terms `f / g` with `g ≠ 0`
and no prime dividing both `f` and `g`. -/
theorem exists_coprime_pair {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (u v : R) (hv : v ≠ 0) :
    ∃ f g : R, g ≠ 0 ∧ u * g = f * v ∧ ∀ p : R, Prime p → p ∣ f → ¬ p ∣ g := by
  classical
  suffices h : ∀ n : ℕ, ∀ (f g : R), g ≠ 0 →
      (UniqueFactorizationMonoid.factors g).card ≤ n →
      ∃ f' g' : R, g' ≠ 0 ∧ f * g' = f' * g ∧ ∀ p : R, Prime p → p ∣ f' → ¬ p ∣ g' by
    exact h (UniqueFactorizationMonoid.factors v).card u v hv le_rfl
  intro n
  induction n with
  | zero =>
    intro f g hg hcard
    refine ⟨f, g, hg, rfl, fun p hp _ hpg ↦ ?_⟩
    have hfac0 : UniqueFactorizationMonoid.factors g = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hunit : IsUnit g := (UniqueFactorizationMonoid.factors_eq_zero hg).mp hfac0
    exact hp.not_isUnit (isUnit_of_dvd_unit hpg hunit)
  | succ n ih =>
    intro f g hg hcard
    by_cases hcop : ∀ p : R, Prime p → p ∣ f → ¬ p ∣ g
    · exact ⟨f, g, hg, rfl, hcop⟩
    · push Not at hcop
      obtain ⟨p, hp, hpf, hpg⟩ := hcop
      obtain ⟨f₁, rfl⟩ := hpf
      obtain ⟨g₁, rfl⟩ := hpg
      have hg₁ : g₁ ≠ 0 := right_ne_zero_of_mul hg
      have hcard_lt : (UniqueFactorizationMonoid.factors g₁).card <
          (UniqueFactorizationMonoid.factors (p * g₁)).card := by
        have hrel := UniqueFactorizationMonoid.factors_mul hp.ne_zero hg₁
        have hlen := Multiset.card_eq_card_of_rel hrel
        rw [Multiset.card_add, UniqueFactorizationMonoid.card_factors_of_irreducible hp.irreducible] at hlen
        omega
      obtain ⟨f', g', hg', heq, hcop'⟩ := ih f₁ g₁ hg₁ (by omega)
      refine ⟨f', g', hg', ?_, hcop'⟩
      calc p * f₁ * g' = p * (f₁ * g') := by ring
        _ = p * (f' * g₁) := by rw [heq]
        _ = f' * (p * g₁) := by ring

/-- If `h = f * g` in a multivariate polynomial ring, with `g` homogeneous of degree `3` and
`h` homogeneous of degree `4`, then `h = f.homogeneousComponent 1 * g`. -/
theorem eq_homogeneousComponent_one_mul {E σ : Type*} [CommSemiring E]
    {f g h : MvPolynomial σ E} (hg : g.IsHomogeneous 3) (hh : h.IsHomogeneous 4)
    (heq : h = f * g) :
    h = f.homogeneousComponent 1 * g := by
  classical
  have hdeg_eq : ∀ d : σ →₀ ℕ, Finsupp.degree d = Finsupp.weight 1 d := fun d ↦ by
    simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]; rfl
  have hh4 : h.homogeneousComponent 4 = h := by
    ext d; rw [coeff_homogeneousComponent]
    by_cases hd : Finsupp.degree d = 4
    · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hd h']
    · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hd]
      by_contra hne; exact hd ((hdeg_eq d).trans (hh (Ne.symm hne)))
  have h1 := congrArg (MvPolynomial.homogeneousComponent 4) heq
  rw [hh4] at h1
  rw [h1]
  ext d
  rw [coeff_homogeneousComponent]
  by_cases hd : Finsupp.degree d = 4
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hd h', coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hab
    by_cases hgb : g.coeff ab.2 = 0
    · simp [hgb]
    · have hb_deg : Finsupp.degree ab.2 = 3 := (hdeg_eq ab.2).trans (hg hgb)
      have ha_deg : Finsupp.degree ab.1 = 1 := by
        have hsum : Finsupp.degree (ab.1 + ab.2) = Finsupp.degree ab.1 + Finsupp.degree ab.2 :=
          map_add Finsupp.degree ab.1 ab.2
        rw [hadd] at hsum
        omega
      rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h' ↦ absurd ha_deg h']
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hd]
    have hprod_hom : (f.homogeneousComponent 1 * g).IsHomogeneous 4 :=
      (homogeneousComponent_isHomogeneous 1 f).mul hg
    by_contra hne
    exact hd ((hdeg_eq d).trans (hprod_hom (Ne.symm hne)))

end UFDPoleRemoval

section Perturbation

variable {K : Type*} [Field K] [CharZero K]

/-- Rational function field `E = K(t₀, t₁, t₂, t₃)` over the four layer parameters. -/
abbrev LayerFrac (K : Type*) [Field K] := FractionRing (MvPolynomial (Fin 4) K)

/-- Polynomial ring `Re = E[e_M : |M| ≤ 3]` in the 26 initial deviations. -/
abbrev DevPoly (K : Type*) [Field K] := MvPolynomial (InitialVertex 4) (LayerFrac K)

/-- Scalar embedding `K →+* LayerFrac K`. -/
noncomputable def kToE : K →+* LayerFrac K :=
  (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K)).comp MvPolynomial.C

/-- Scalar embedding `K →+* DevPoly K`. -/
noncomputable def kToRe : K →+* DevPoly K :=
  MvPolynomial.C.comp kToE

/-- The layer parameter `t_k ∈ LayerFrac K`. -/
noncomputable def tE (k : Fin 4) : LayerFrac K :=
  algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (MvPolynomial.X k)

omit [CharZero K] in
theorem kToE_injective [CharZero K] : Function.Injective (kToE (K := K)) :=
  (IsFractionRing.injective (MvPolynomial (Fin 4) K) (LayerFrac K)).comp
    (MvPolynomial.C_injective (R := K) (σ := Fin 4))

theorem kToE_eq_zero_iff (c : K) : kToE c = 0 ↔ c = 0 :=
  map_eq_zero_iff kToE kToE_injective

/-- Exact ring homomorphism `φ : 𝓡 →+* Polynomial (DevPoly K)` sending
`X w ↦ t_{|w|} + ε * e_w`. -/
noncomputable def perturbHom :
    MvPolynomial (InitialVertex 4) K →+* Polynomial (DevPoly K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp kToRe)
    (fun w : InitialVertex 4 ↦
      Polynomial.C (MvPolynomial.C (tE ⟨Cube.weight w.1, by have := w.2; omega⟩)) +
        Polynomial.X * Polynomial.C (MvPolynomial.X w : DevPoly K))

omit [CharZero K] in
@[simp] theorem perturbHom_C [CharZero K] (c : K) :
    perturbHom (C c) = Polynomial.C (MvPolynomial.C (kToE c)) := by
  simp [perturbHom, kToRe]

omit [CharZero K] in
@[simp] theorem perturbHom_X [CharZero K] (w : InitialVertex 4) :
    perturbHom (X w) =
      Polynomial.C (MvPolynomial.C (tE ⟨Cube.weight w.1, by have := w.2; omega⟩)) +
        Polynomial.X * Polynomial.C (MvPolynomial.X w : DevPoly K) := by
  simp [perturbHom]

/-- Linear deviation form `a_i = ∑_{v ≠ T} h_v * e_{lowerInit i v} ∈ DevPoly K`. -/
noncomputable def aForm (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : DevPoly K :=
  ∑ v : Vertex 4,
    if hv : v = top4V then 0
    else MvPolynomial.C (kToE (hCoeff P v)) * MvPolynomial.X (lowerInit i v hv)

/-- Coefficient vector of `aForm P i` on `InitialVertex 4`. -/
noncomputable def aVec (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (w : InitialVertex 4) :
    LayerFrac K :=
  (aForm P i).coeff (Finsupp.single w 1)

omit [CharZero K] in
theorem aForm_totalDegree_le [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    (aForm P i).totalDegree ≤ 1 := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
  split_ifs
  · simp
  · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])

theorem aForm_eq_sum_aVec (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    aForm P i = ∑ w : InitialVertex 4, MvPolynomial.C (aVec P i w) * MvPolynomial.X w := by
  classical
  have hdeg := aForm_totalDegree_le P i
  have h0 : (aForm P i).coeff 0 = 0 := by
    simp only [aForm, coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · simp
    · rw [coeff_C_mul, coeff_X]
      simp [Finsupp.single_ne_zero.mpr one_ne_zero]
  ext d
  by_cases hd0 : d = 0
  · subst hd0; rw [h0]
    simp only [coeff_sum, coeff_C_mul, coeff_X]
    symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp [Finsupp.single_ne_zero.mpr one_ne_zero]
  · simp only [coeff_sum, coeff_C_mul, coeff_X]
    by_cases hle : d.sum (fun _ e ↦ e) ≤ 1
    · have hle' : ∑ u ∈ d.support, d u ≤ 1 := hle
      obtain ⟨w, hw⟩ : ∃ w, d = Finsupp.single w 1 := by
        obtain ⟨w, hwm⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hwpos : 0 < d w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
        have hwle := Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hwm
        have hweq : d w = 1 := by omega
        refine ⟨w, ?_⟩
        ext u; by_cases huw : u = w
        · subst u; simp [hweq]
        · rw [Finsupp.single_eq_of_ne huw]
          by_contra hunz
          have hum : u ∈ d.support := Finsupp.mem_support_iff.mpr hunz
          have hpair := Finset.add_le_sum (s := d.support) (f := fun x ↦ d x)
            (fun _ _ ↦ Nat.zero_le _) hwm hum (Ne.symm huw)
          have hupos : 0 < d u := Nat.pos_of_ne_zero hunz; omega
      subst hw
      rw [Finset.sum_eq_single w]
      · simp [aVec]
      · intro u _ huw
        have hne : Finsupp.single u (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦ by
          have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f u) heq; simp [huw] at this
        simp [hne]
      · intro hw'; exact absurd (Finset.mem_univ w) hw'
    · have hzero : (aForm P i).coeff d = 0 := by
        by_contra hne
        exact hle ((le_totalDegree (mem_support_iff.mpr hne)).trans hdeg)
      rw [hzero]
      symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : Finsupp.single w (1 : ℕ) ≠ d := fun heq ↦ hle (by rw [← heq]; simp)
      simp [hne]

omit [CharZero K] in
theorem aForm_isHomogeneous [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    (aForm P i).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
  split_ifs
  · exact isHomogeneous_zero _ _ _
  · simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X (LayerFrac K) _)

omit [CharZero K] in
theorem coeff_aForm_of_val_true [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {w : InitialVertex 4} (hw : w.1 i = true) :
    (aForm P i).coeff (Finsupp.single w 1) = 0 := by
  simp only [aForm, coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  split_ifs with hv
  · simp
  · rw [coeff_C_mul, coeff_X]
    have hne : lowerInit i v hv ≠ w := fun heq ↦ by
      have h1 := congrArg (fun u : InitialVertex 4 ↦ u.1 i) heq
      rw [lowerInit_val_self, hw] at h1; exact Bool.false_ne_true h1
    have hne' : Finsupp.single (lowerInit i v hv) (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦
      hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f w) heq; simp [hne] at this)
    simp [hne']

omit [CharZero K] in
theorem coeff_aForm_lowerInit [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {v : Vertex 4} (hv : v ≠ top4V) :
    (aForm P i).coeff (Finsupp.single (lowerInit i v hv) 1) = kToE (hCoeff P v) := by
  simp only [aForm, coeff_sum]
  rw [Finset.sum_eq_single v]
  · simp [hv, coeff_C_mul, coeff_X]
  · intro u _ huv
    split_ifs with hu
    · simp
    · rw [coeff_C_mul, coeff_X]
      have hne : lowerInit i u hu ≠ lowerInit i v hv := fun heq ↦ huv (lowerInit_injective i hu hv heq)
      have hne' : Finsupp.single (lowerInit i u hu) (1 : ℕ) ≠ Finsupp.single (lowerInit i v hv) 1 := fun heq ↦
        hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (lowerInit i v hv)) heq; simp [hne] at this)
      simp [hne']
  · intro h; exact absurd (Finset.mem_univ v) h

theorem coeff_aForm_missPair (P : MvPolynomial (Vertex 4) K) {i j : Fin 5} (hij : i ≠ j) :
    (aForm P i).coeff (Finsupp.single (missPair i j hij) 1) = kToE (rCoeff P (dIdx i j)) := by
  rw [missPair_symm hij, ← lowerInit_lagW3_dIdx hij.symm]
  exact coeff_aForm_lowerInit P i (lagW3_ne_top4V _)

/-- Upper raw slope linear deviation form `u_i = ∑_{|v| ≤ 2} h_v * e_{upperInit i v} ∈ DevPoly K`. -/
noncomputable def uSlopeForm (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : DevPoly K :=
  ∑ v : Vertex 4,
    if hv : Cube.weight v ≤ 2 then
      MvPolynomial.C (kToE (hCoeff P v)) * MvPolynomial.X (upperInit i v hv)
    else 0

/-- Linear deviation form `c_{ij} = ∑_{|v| ≤ 2} q_{ν_{d_i(j)}, v} * e_{upperInit i v} ∈ DevPoly K`. -/
noncomputable def cForm (P : MvPolynomial (Vertex 4) K) (i j : Fin 5) : DevPoly K :=
  ∑ v : Vertex 4,
    if hv : Cube.weight v ≤ 2 then
      MvPolynomial.C (kToE (quadCoeff P (lagW3 (dIdx i j)) v)) * MvPolynomial.X (upperInit i v hv)
    else 0

omit [CharZero K] in
theorem cForm_isHomogeneous [CharZero K] (P : MvPolynomial (Vertex 4) K) (i j : Fin 5) :
    (cForm P i j).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun v _ ↦ ?_
  split_ifs
  · simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X (LayerFrac K) _)
  · exact isHomogeneous_zero _ _ _

omit [CharZero K] in
theorem coeff_cForm_of_val_false [CharZero K] (P : MvPolynomial (Vertex 4) K) (i j : Fin 5)
    {w : InitialVertex 4} (hw : w.1 i = false) :
    (cForm P i j).coeff (Finsupp.single w 1) = 0 := by
  simp only [cForm, coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  split_ifs with hv
  · rw [coeff_C_mul, coeff_X]
    have hne : upperInit i v hv ≠ w := fun heq ↦ by
      have h1 := congrArg (fun u : InitialVertex 4 ↦ u.1 i) heq
      rw [upperInit_val_self, hw] at h1; exact Bool.false_ne_true h1.symm
    have hne' : Finsupp.single (upperInit i v hv) (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦
      hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f w) heq; simp [hne] at this)
    simp [hne']
  · simp

/-- Shifted affine expression `C_n(t₁, t₂, t₃) = b_{ν_n} + ∑_{|v| ≤ 2} q_{ν_n, v} t_{|v|+1} ∈ LayerFrac K`. -/
noncomputable def Cval (P : MvPolynomial (Vertex 4) K) (n : Fin 4) : LayerFrac K :=
  kToE (linCoeff P (lagW3 n)) +
    ∑ v : Vertex 4,
      if hv : Cube.weight v ≤ 2 then
        kToE (quadCoeff P (lagW3 n) v) * tE ⟨Cube.weight v + 1, by omega⟩
      else 0

/-- Shifted affine polynomial `Cpoly P n ∈ K[t₀, t₁, t₂, t₃]` in variables `t₁, t₂, t₃`. -/
noncomputable def Cpoly (P : MvPolynomial (Vertex 4) K) (n : Fin 4) : MvPolynomial (Fin 4) K :=
  C (linCoeff P (lagW3 n)) +
    ∑ v : Vertex 4,
      if hv : Cube.weight v ≤ 2 then
        C (quadCoeff P (lagW3 n) v) * X ⟨Cube.weight v + 1, by omega⟩
      else 0

omit [CharZero K] in
theorem algebraMap_Cpoly [CharZero K] (P : MvPolynomial (Vertex 4) K) (n : Fin 4) :
    algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (Cpoly P n) = Cval P n := by
  simp only [Cpoly, Cval, map_add, map_sum, kToE, RingHom.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp [map_mul, tE]

/-- Exact perturbation of `lowerA4 i`: `φ (lowerA4 i) = ε * aForm i`. -/
theorem perturbHom_lowerA4 (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P) (hA : layerA P = 0)
    (i : Fin 5) :
    perturbHom (lowerA4 (polyFn P) i) = Polynomial.X * Polynomial.C (aForm P i) := by
  rw [lowerA4_eq_sum_of_layerA_zero hQ hA i, map_sum]
  have hterm : ∀ v : Vertex 4,
      perturbHom (if hv : v = top4V then 0 else C (hCoeff P v) * X (lowerInit i v hv)) =
      (if hv : v = top4V then 0 else
        Polynomial.C (MvPolynomial.C (kToE (hCoeff P v) *
          tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩))) +
      Polynomial.X * Polynomial.C (if hv : v = top4V then 0 else
        MvPolynomial.C (kToE (hCoeff P v)) * MvPolynomial.X (lowerInit i v hv)) := by
    intro v
    split_ifs with hv
    · simp
    · rw [map_mul, perturbHom_C, perturbHom_X, mul_add, map_mul, map_mul, map_mul]
      ring
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
  have h0 : (∑ v : Vertex 4, if hv : v = top4V then (0 : Polynomial (DevPoly K)) else
      Polynomial.C (MvPolynomial.C (kToE (hCoeff P v) *
        tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩))) = 0 := by
    have hinner : (∑ v : Vertex 4, if hv : v = top4V then (0 : LayerFrac K) else
        kToE (hCoeff P v) * tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩) = 0 := by
      have hgroup : (∑ v : Vertex 4, if hv : v = top4V then (0 : LayerFrac K) else
          kToE (hCoeff P v) * tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩) =
          ∑ k : Fin 4, (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.1),
            kToE (hCoeff P v)) * tE k := by
        have hrhs : (∑ k : Fin 4, (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.1),
              kToE (hCoeff P v)) * tE k) =
            ∑ k : Fin 4, ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.1),
              (if hv : v = top4V then (0 : LayerFrac K) else
                kToE (hCoeff P v) * tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hwk : Cube.weight v = k.1 := (Finset.mem_filter.mp hv).2
          have hvne : v ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hwk; omega
          simp only [hvne, dite_false]
          congr 2; exact Fin.ext (by simp [weight_lowerInit, hwk])
        rw [hrhs, ← Finset.sum_biUnion]
        · symm
          refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ (fun _ _ ↦ rfl)
          intro v hv
          rw [Finset.mem_sdiff] at hv
          have hvtop : v = top4V := by
            by_contra hne
            have hle := Cube.CountingCompletion.weight_le v
            have h4 : Cube.weight v ≠ 4 := fun h ↦ hne ((weight_eq_four_iff v).mp h)
            exact hv.2 (Finset.mem_biUnion.mpr ⟨⟨Cube.weight v, by omega⟩, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩)
          simp [hvtop]
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v h1 h2
          exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [hgroup]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← map_sum, sum_hCoeff_weight_eq_zero_of_layerA_zero hQ hA k, map_zero, zero_mul]
    have hmap : (∑ v : Vertex 4, if hv : v = top4V then (0 : Polynomial (DevPoly K)) else
        Polynomial.C (MvPolynomial.C (kToE (hCoeff P v) *
          tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩))) =
        Polynomial.C (MvPolynomial.C (∑ v : Vertex 4, if hv : v = top4V then (0 : LayerFrac K) else
          kToE (hCoeff P v) * tE ⟨Cube.weight (lowerInit i v hv).1, by have := (lowerInit i v hv).2; omega⟩)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [hmap, hinner, map_zero, map_zero]
  rw [h0, zero_add]; rfl

/-- Exact perturbation of `upperRawSlope P i`: `φ (upperRawSlope i) = ε * uSlopeForm i`. -/
theorem perturbHom_upperRawSlope (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P) (hA : layerA P = 0)
    (i : Fin 5) :
    perturbHom (upperRawSlope P i) = Polynomial.X * Polynomial.C (uSlopeForm P i) := by
  rw [upperRawSlope, topSlope_eq hQ, linCoeff_top4V_eq_zero_of_layerA_zero hQ hA, map_zero, zero_add,
    map_sum, map_sum]
  have hterm : ∀ v : Vertex 4,
      perturbHom (aeval (upperInitVec i) (C (hCoeff P v) * X v)) =
      (if hv : Cube.weight v ≤ 2 then
        Polynomial.C (MvPolynomial.C (kToE (hCoeff P v) *
          tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩))
      else 0) +
      Polynomial.X * Polynomial.C (if hv : Cube.weight v ≤ 2 then
        MvPolynomial.C (kToE (hCoeff P v)) * MvPolynomial.X (upperInit i v hv) else 0) := by
    intro v
    rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec]
    split_ifs with hv
    · rw [map_mul, perturbHom_C, perturbHom_X, mul_add, map_mul, map_mul, map_mul]; ring
    · simp
  rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum]
  have h0 : (∑ v : Vertex 4, if hv : Cube.weight v ≤ 2 then
      Polynomial.C (MvPolynomial.C (kToE (hCoeff P v) *
        tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩))
      else (0 : Polynomial (DevPoly K))) = 0 := by
    have hinner : (∑ v : Vertex 4, if hv : Cube.weight v ≤ 2 then
        kToE (hCoeff P v) * tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩
        else (0 : LayerFrac K)) = 0 := by
      have hgroup : (∑ v : Vertex 4, if hv : Cube.weight v ≤ 2 then
          kToE (hCoeff P v) * tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩
          else (0 : LayerFrac K)) =
          ∑ k : Fin 3, (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.1),
            kToE (hCoeff P v)) * tE k.succ := by
        have hrhs : (∑ k : Fin 3, (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.1),
              kToE (hCoeff P v)) * tE k.succ) =
            ∑ k : Fin 3, ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.1),
              (if hv : Cube.weight v ≤ 2 then
                kToE (hCoeff P v) * tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩
              else (0 : LayerFrac K)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hwk : Cube.weight v = k.1 := (Finset.mem_filter.mp hv).2
          have hle : Cube.weight v ≤ 2 := by omega
          simp only [hle, dite_true]
          congr 2; ext; simp [weight_upperInit, hwk]
        rw [hrhs, ← Finset.sum_biUnion]
        · symm
          refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ (fun _ _ ↦ rfl)
          intro v hv
          rw [Finset.mem_sdiff] at hv
          have hgt : ¬ Cube.weight v ≤ 2 := fun hle ↦
            hv.2 (Finset.mem_biUnion.mpr ⟨⟨Cube.weight v, by omega⟩, Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩)
          simp [hgt]
        · intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro v h1 h2
          exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [hgroup]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← map_sum, show (Finset.univ.filter fun v : Vertex 4 ↦ Cube.weight v = k.1) =
          Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = k.castSucc.1) from rfl,
        sum_hCoeff_weight_eq_zero_of_layerA_zero hQ hA k.castSucc, map_zero, zero_mul]
    have hmap : (∑ v : Vertex 4, if hv : Cube.weight v ≤ 2 then
        Polynomial.C (MvPolynomial.C (kToE (hCoeff P v) *
          tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩))
        else (0 : Polynomial (DevPoly K))) =
        Polynomial.C (MvPolynomial.C (∑ v : Vertex 4, if hv : Cube.weight v ≤ 2 then
          kToE (hCoeff P v) * tE ⟨Cube.weight (upperInit i v hv).1, by have := (upperInit i v hv).2; omega⟩
          else (0 : LayerFrac K))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [hmap, hinner, map_zero, map_zero]
  rw [h0, zero_add]; rfl

/-- Exact perturbation of `upperC P i j`: `φ (upperC i j) = Cval (dIdx i j) + ε * cForm i j`. -/
theorem perturbHom_upperC (P : MvPolynomial (Vertex 4) K) (i j : Fin 5) :
    perturbHom (upperC P i j) =
      Polynomial.C (MvPolynomial.C (Cval P (dIdx i j))) +
        Polynomial.X * Polynomial.C (cForm P i j) := by
  rw [upperC, tripleLin, map_add, aeval_C, algebraMap_eq, map_add, perturbHom_C, map_sum, map_sum]
  have hsum_eq : (∑ v ∈ lowVerts, perturbHom (aeval (upperInitVec i) (C (quadCoeff P (lagW3 (dIdx i j)) v) * X v))) =
      ∑ v : Vertex 4,
        ((if hv : Cube.weight v ≤ 2 then
          Polynomial.C (MvPolynomial.C (kToE (quadCoeff P (lagW3 (dIdx i j)) v) *
            tE ⟨Cube.weight v + 1, by omega⟩))
        else 0) +
        Polynomial.X * Polynomial.C (if hv : Cube.weight v ≤ 2 then
          MvPolynomial.C (kToE (quadCoeff P (lagW3 (dIdx i j)) v)) * MvPolynomial.X (upperInit i v hv) else 0)) := by
    refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
    · intro v hv
      rw [Finset.mem_sdiff] at hv
      have hgt : ¬ Cube.weight v ≤ 2 := fun hle ↦ hv.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩)
      simp [hgt]
    · intro v hv
      have hle : Cube.weight v ≤ 2 := (Finset.mem_filter.mp hv).2
      simp only [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, hle, dite_true,
        perturbHom_C, perturbHom_X, mul_add]
      have hw : (⟨Cube.weight (upperInit i v hle).1, by have := (upperInit i v hle).2; omega⟩ : Fin 4) =
          ⟨Cube.weight v + 1, by omega⟩ := by ext; exact weight_upperInit i v hle
      rw [hw]
      ring
  rw [hsum_eq, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, ← add_assoc]
  congr 1
  rw [Cval, map_add, map_add, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp

/-- Evaluating a polynomial at `ε = 0` after `perturbHom` sends `X w ↦ t_{|w|}`. -/
theorem coeff_zero_perturbHom (f : MvPolynomial (InitialVertex 4) K) :
    (perturbHom f).coeff 0 =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K)
        (MvPolynomial.rename (fun w : InitialVertex 4 ↦
          (⟨Cube.weight w.1, by have := w.2; omega⟩ : Fin 4)) f)) := by
  rw [Polynomial.coeff_zero_eq_eval_zero (perturbHom f)]
  induction f using MvPolynomial.induction_on with
  | C c => simp [kToE]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq, map_add, map_add]
  | mul_X p w ih =>
    rw [map_mul, map_mul, Polynomial.eval_mul, ih, perturbHom_X, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero,
      rename_X, map_mul, map_mul, tE]

omit [CharZero K] in
/-- Evaluating `P` at `v ↦ (if v = top4V then 0 else X ⟨weight v, ...⟩)` gives `layerB P`. -/
theorem eval_layerB_eq [CharZero K] (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P) :
    MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial (Fin 4) K)
      else MvPolynomial.X ⟨Cube.weight v, by
        have hle := Cube.CountingCompletion.weight_le v
        have h4 : Cube.weight v ≠ 4 := fun h ↦ hv ((weight_eq_four_iff v).mp h)
        omega⟩) P = layerB P := by
  let ψ : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (fun k : Fin 5 ↦ if hk : k.1 < 4 then MvPolynomial.X ⟨k.1, hk⟩ else 0)
  have h1 : ψ (layerPoly P) = layerB P := by
    rw [layerPoly_eq_A_B hQ, map_add, map_mul]
    have hX4 : ψ (MvPolynomial.X 4) = 0 := by simp [ψ]
    rw [hX4, mul_zero, zero_add]
    have hcomp : ∀ q : MvPolynomial (Fin 4) K, ψ (MvPolynomial.rename Fin.castSucc q) = q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [ψ]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | mul_X a k ih => rw [map_mul, rename_X, map_mul, ih]; simp [ψ, k.2]
    exact hcomp (layerB P)
  rw [← h1, layerPoly]
  clear h1 hQ
  induction P using MvPolynomial.induction_on with
  | C c => simp [ψ]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | mul_X a v ih =>
    rw [map_mul, map_mul, map_mul, ih]
    congr 1
    rw [rename_X, aeval_X, aeval_X]
    by_cases hv : v = top4V
    · subst hv; simp [weightFin5_top4V]
    · have hle := Cube.CountingCompletion.weight_le v
      have h4 : Cube.weight v ≠ 4 := fun h ↦ hv ((weight_eq_four_iff v).mp h)
      have hlt : (weightFin5 v).1 < 4 := by simp [weightFin5]; omega
      simp only [hv, hlt, dite_false, dite_true]
      congr 1

/-- Constant term (`ε^0`) of `perturbHom (lowerB4 (polyFn P) i)` is `B0 = algebraMap (layerB P)`. -/
theorem coeff_zero_perturbHom_lowerB4 (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P) (i : Fin 5) :
    (perturbHom (lowerB4 (polyFn P) i)).coeff 0 =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (layerB P)) := by
  rw [coeff_zero_perturbHom, lowerB4_eq_aeval hQ i]
  congr 2
  rw [← eval_layerB_eq P hQ, topFree]
  clear hQ
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a v ih =>
    simp only [map_mul, ih]
    congr 1
    by_cases hv : v = top4V
    · subst hv; simp
    · simp only [aeval_X, update_of_ne hv, hv, dite_false]
      have hlv : lowerVec4 0 i v = (X (lowerInit i v hv) : MvPolynomial (InitialVertex 4) K) := by
        simp [lowerVec4, lower4_of_ne_top i hv, lowerInit]
      rw [hlv, rename_X]
      congr 1; ext; exact weight_lowerInit i v hv

private theorem coeff_mul_of_low_zero {R : Type*} [Semiring R] {p q : Polynomial R} {a b : ℕ}
    (hp : ∀ m < a, p.coeff m = 0) (hq : ∀ m < b, q.coeff m = 0) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro xy hxy hne
    have hsum := Finset.mem_antidiagonal.mp hxy
    by_cases h1 : xy.1 < a
    · rw [hp xy.1 h1, zero_mul]
    · have h2 : xy.2 < b := by
        by_contra hge
        exact hne (Prod.ext (by omega) (by omega))
      rw [hq xy.2 h2, mul_zero]
  · intro hab; exact absurd ((Finset.mem_antidiagonal (n := a + b) (a := (a, b))).mpr rfl) hab

theorem perturbHom_prod_lowerA4 (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P)
    (hA : layerA P = 0) (s : Finset (Fin 5)) :
    perturbHom (∏ l ∈ s, lowerA4 (polyFn P) l) =
      Polynomial.X ^ s.card * Polynomial.C (∏ l ∈ s, aForm P l) := by
  rw [map_prod]
  have h1 : (∏ l ∈ s, perturbHom (lowerA4 (polyFn P) l)) =
      ∏ l ∈ s, (Polynomial.X * Polynomial.C (aForm P l)) :=
    Finset.prod_congr rfl fun l _ ↦ perturbHom_lowerA4 P hQ hA l
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, map_prod]

/-- Cleared denominator `Dpoly P i ∈ DevPoly K`. -/
noncomputable def Dpoly (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : DevPoly K :=
  ∑ j ∈ Finset.univ.erase i,
    MvPolynomial.C (kToE (rCoeff P (dIdx i j))) * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l

/-- Cleared quadratic numerator `Npoly P i ∈ DevPoly K`. -/
noncomputable def Npoly (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : DevPoly K :=
  ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
    if j < k then
      MvPolynomial.C (kToE (sCoeff P (dIdx i j) (dIdx i k))) *
        ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, aForm P l
    else 0

/-- Cleared linear numerator `Mpoly P i ∈ DevPoly K`. -/
noncomputable def Mpoly (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : DevPoly K :=
  ∑ j ∈ Finset.univ.erase i,
    MvPolynomial.C (Cval P (dIdx i j)) * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l

omit [CharZero K] in
theorem Dpoly_eq_aeval [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    Dpoly P i = MvPolynomial.aeval (aForm P) (Dform (fun n ↦ kToE (rCoeff P n)) i) := by
  simp [Dpoly, Dform, map_sum, map_mul, map_prod]

omit [CharZero K] in
theorem Npoly_eq_aeval [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    Npoly P i = MvPolynomial.aeval (aForm P) (Nform (fun a b ↦ kToE (sCoeff P a b)) i) := by
  simp only [Npoly, Nform, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> simp [map_mul, map_prod]

omit [CharZero K] in
theorem Mpoly_eq_aeval [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    Mpoly P i = MvPolynomial.aeval (aForm P) (Mform (Cval P) i) := by
  simp [Mpoly, Mform, map_sum, map_mul, map_prod]

theorem Dpoly_isHomogeneous (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    (Dpoly P i).IsHomogeneous 3 := by
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hcard : ((Finset.univ.erase i).erase j).card = 3 := by
    rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ l ∈ (Finset.univ.erase i).erase j, aForm P l).IsHomogeneous 3 := by
    have hp := IsHomogeneous.prod ((Finset.univ.erase i).erase j) (aForm P) (fun _ ↦ 1)
      (fun l _ ↦ aForm_isHomogeneous P l)
    simpa [hcard] using hp
  simpa using (isHomogeneous_C _ _).mul hprod

omit [CharZero K] in
/-- Exact polynomial identity in `DevPoly K`:
`aForm k * Dpoly k - aForm (k+1) * Dpoly (k+1) = r_k * (aForm k - aForm (k+1)) * ∏_{l ≠ k, k+1} aForm l`. -/
theorem aForm_mul_Dpoly_sub [CharZero K] (P : MvPolynomial (Vertex 4) K) (k : Fin 4) :
    aForm P k.castSucc * Dpoly P k.castSucc - aForm P k.succ * Dpoly P k.succ =
      MvPolynomial.C (kToE (rCoeff P k)) * (aForm P k.castSucc - aForm P k.succ) *
        ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aForm P l := by
  have hk_ne : k.castSucc ≠ k.succ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h1 : aForm P k.castSucc * Dpoly P k.castSucc =
      ∑ j ∈ Finset.univ.erase k.castSucc,
        MvPolynomial.C (kToE (rCoeff P (dIdx k.castSucc j))) *
          ∏ l ∈ Finset.univ.erase j, aForm P l := by
    rw [Dpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k.castSucc ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    have hp : ∏ l ∈ Finset.univ.erase j, aForm P l =
        aForm P k.castSucc * ∏ l ∈ (Finset.univ.erase k.castSucc).erase j, aForm P l := by
      rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ hkj]
    rw [hp]; ring
  have h2 : aForm P k.succ * Dpoly P k.succ =
      ∑ j ∈ Finset.univ.erase k.succ,
        MvPolynomial.C (kToE (rCoeff P (dIdx k.succ j))) *
          ∏ l ∈ Finset.univ.erase j, aForm P l := by
    rw [Dpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj : k.succ ∈ Finset.univ.erase j :=
      Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
    have hp : ∏ l ∈ Finset.univ.erase j, aForm P l =
        aForm P k.succ * ∏ l ∈ (Finset.univ.erase k.succ).erase j, aForm P l := by
      rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ hkj]
    rw [hp]; ring
  rw [h1, h2]
  have hm1 : k.succ ∈ Finset.univ.erase k.castSucc :=
    Finset.mem_erase.mpr ⟨Ne.symm hk_ne, Finset.mem_univ _⟩
  have hm2 : k.castSucc ∈ Finset.univ.erase k.succ :=
    Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
  have htail : (∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
      MvPolynomial.C (kToE (rCoeff P (dIdx k.castSucc j))) * ∏ l ∈ Finset.univ.erase j, aForm P l) =
      ∑ j ∈ (Finset.univ.erase k.succ).erase k.castSucc,
        MvPolynomial.C (kToE (rCoeff P (dIdx k.succ j))) * ∏ l ∈ Finset.univ.erase j, aForm P l := by
    rw [Finset.erase_right_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ k.castSucc := (Finset.mem_erase.mp hj).1
    have hj1 : j ≠ k.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hd : dIdx k.castSucc j = dIdx k.succ j := by
      fin_cases k <;> fin_cases j <;> first | exact absurd rfl hj0 | exact absurd rfl hj1 | rfl
    rw [hd]
  rw [htail]
  have hd1 : dIdx k.castSucc k.succ = k := by fin_cases k <;> rfl
  have hd2 : dIdx k.succ k.castSucc = k := by fin_cases k <;> rfl
  rw [hd1, hd2]
  have hp1 : ∏ l ∈ Finset.univ.erase k.succ, aForm P l =
      aForm P k.castSucc * ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aForm P l := by
    rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ hm2]
  have hp2 : ∏ l ∈ Finset.univ.erase k.castSucc, aForm P l =
      aForm P k.succ * ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aForm P l := by
    rw [Finset.mul_prod_erase _ _ hm1]
  rw [hp1, hp2]; ring

/-- Low-order coefficients of `perturbHom (upperA4 (polyFn P) i)`. -/
theorem perturbHom_upperA4_coeffs (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P) (hA : layerA P = 0)
    (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0) (i : Fin 5) :
    (∀ m < 3, (perturbHom (upperA4 (polyFn P) i)).coeff m = 0) ∧
    (perturbHom (upperA4 (polyFn P) i)).coeff 3 =
      -(MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (layerB P)) * Dpoly P i) ∧
    (perturbHom (upperA4 (polyFn P) i)).coeff 4 =
      -∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (kToE (rCoeff P (dIdx i j))) *
          (perturbHom (lowerB4 (polyFn P) j)).coeff 1 *
          ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
  have hup := upperA4_eq_quadric hQ hL i
  have hφ : perturbHom (upperA4 (polyFn P) i) =
      Polynomial.X ^ 5 * Polynomial.C (uSlopeForm P i * ∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i,
        Polynomial.X ^ 3 *
          (Polynomial.C (MvPolynomial.C (kToE (rCoeff P (dIdx i j))) *
            ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) *
          perturbHom (lowerB4 (polyFn P) j)) := by
    rw [hup, map_sub, map_mul, perturbHom_upperRawSlope P hQ hA i,
      perturbHom_prod_lowerA4 P hQ hA, map_sum]
    have hcard4 : (Finset.univ.erase i).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard4]
    congr 1
    · rw [map_mul]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, map_mul, perturbHom_C, perturbHom_prod_lowerA4 P hQ hA]
      have hcard3 : ((Finset.univ.erase i).erase j).card = 3 := by
        rw [Finset.card_erase_of_mem hj, hcard4]
      rw [hcard3, map_mul]; ring
  rw [hφ]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero (fun j _ ↦ by rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]),
      neg_zero]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff]
    congr 1
    rw [Dpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
      Polynomial.coeff_C_mul, coeff_zero_perturbHom_lowerB4 P hQ j]
    ring
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
      show 4 - 3 = 1 by rfl, Polynomial.coeff_C_mul]
    ring

/-- Low-order coefficients of `perturbHom (upperB4 (polyFn P) i)` (general case, `ε^2`). -/
theorem perturbHom_upperB4_coeff_two (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P) (hA : layerA P = 0)
    (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0) (i : Fin 5) :
    (∀ m < 2, (perturbHom (upperB4 (polyFn P) i)).coeff m = 0) ∧
    (perturbHom (upperB4 (polyFn P) i)).coeff 2 =
      MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (layerB P)) ^ 2 * Npoly P i := by
  have hup := upperB4_eq_quadric hQ hL i
  have hcard4 : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hφ : perturbHom (upperB4 (polyFn P) i) =
      Polynomial.X ^ 4 * (perturbHom (upperLow P i) * Polynomial.C (∏ l ∈ Finset.univ.erase i, aForm P l)) -
      (∑ j ∈ Finset.univ.erase i,
        Polynomial.X ^ 3 * (perturbHom (upperC P i j) * perturbHom (lowerB4 (polyFn P) j) *
          Polynomial.C (∏ l ∈ (Finset.univ.erase i).erase j, aForm P l))) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        if j < k then
          Polynomial.X ^ 2 *
            (Polynomial.C (MvPolynomial.C (kToE (sCoeff P (dIdx i j) (dIdx i k))) *
              ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, aForm P l) *
            (perturbHom (lowerB4 (polyFn P) j) * perturbHom (lowerB4 (polyFn P) k)))
        else 0 := by
    rw [hup, map_add, map_sub, map_mul, perturbHom_prod_lowerA4 P hQ hA, hcard4, map_sum, map_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, map_mul, perturbHom_prod_lowerA4 P hQ hA, Finset.card_erase_of_mem hj, hcard4]
      ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hjk
      · rw [map_mul, map_mul, map_mul, perturbHom_C, perturbHom_prod_lowerA4 P hQ hA]
        have hk' : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨ne_of_gt hjk, hk⟩
        rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hj, hcard4, map_mul]
        ring
      · simp
  rw [hφ]
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (by omega), zero_sub, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero (fun j _ ↦ by rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]),
      neg_zero, zero_add, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    · simp
  · rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (by omega), zero_sub, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero (fun j _ ↦ by rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]),
      neg_zero, zero_add, Polynomial.finsetSum_coeff, Npoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
        Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero,
        coeff_zero_perturbHom_lowerB4 P hQ j, coeff_zero_perturbHom_lowerB4 P hQ k]
      ring
    · simp

/-- When `∀ n m, sCoeff P n m = 0`, low-order coefficients of `perturbHom (upperB4 (polyFn P) i)`
start at `ε^3` with exact `ε^3` and `ε^4` formulas. -/
theorem perturbHom_upperB4_coeffs_of_s_zero (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P)
    (hA : layerA P = 0) (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    (hs : ∀ n m : Fin 4, sCoeff P n m = 0) (i : Fin 5) :
    (∀ m < 3, (perturbHom (upperB4 (polyFn P) i)).coeff m = 0) ∧
    (perturbHom (upperB4 (polyFn P) i)).coeff 3 =
      -(MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (layerB P)) * Mpoly P i) ∧
    (perturbHom (upperB4 (polyFn P) i)).coeff 4 =
      (perturbHom (upperLow P i)).coeff 0 * (∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i,
        (MvPolynomial.C (Cval P (dIdx i j)) * (perturbHom (lowerB4 (polyFn P) j)).coeff 1 +
          cForm P i j * MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (layerB P))) *
          ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
  have hup := upperB4_eq_quadric hQ hL i
  have hcard4 : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hdouble0 : (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      if j < k then
        C (sCoeff P (dIdx i j) (dIdx i k)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) k *
          ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, lowerA4 (polyFn P) l
      else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [hs]
  rw [hdouble0, add_zero] at hup
  have hφ : perturbHom (upperB4 (polyFn P) i) =
      Polynomial.X ^ 4 * (perturbHom (upperLow P i) * Polynomial.C (∏ l ∈ Finset.univ.erase i, aForm P l)) -
      ∑ j ∈ Finset.univ.erase i,
        Polynomial.X ^ 3 *
          (Polynomial.C (∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) *
            (perturbHom (upperC P i j) * perturbHom (lowerB4 (polyFn P) j))) := by
    rw [hup, map_sub, map_mul, perturbHom_prod_lowerA4 P hQ hA, hcard4, map_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, map_mul, perturbHom_prod_lowerA4 P hQ hA, Finset.card_erase_of_mem hj, hcard4]
      ring
  rw [hφ]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero (fun j _ ↦ by rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]),
      neg_zero]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff]
    congr 1
    rw [Mpoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
      Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, perturbHom_upperC,
      Polynomial.coeff_add, Polynomial.coeff_C_zero, Polynomial.coeff_X_mul_zero, add_zero,
      coeff_zero_perturbHom_lowerB4 P hQ j]
    ring
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
      Nat.sub_self, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
      show 4 - 3 = 1 by rfl, Polynomial.coeff_C_mul, perturbHom_upperC,
      add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul, coeff_zero_perturbHom_lowerB4 P hQ j]
    ring

/-- When `s = 0` and `∀ n, Cval P n = Lval * r_n`, `layerB P` has no `X 3` variable and equals
`aeval (v ↦ X (weight v)) (lowPart P)`, and `(perturbHom (upperLow P i)).coeff 0` equals the
shifted nonzero element `Bplus`. -/
theorem layerB_eq_lowPart_and_Bplus_ne_zero (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P)
    (hA : layerA P = 0) (hB : layerB P ≠ 0) (hs : ∀ n m : Fin 4, sCoeff P n m = 0)
    {Lval : LayerFrac K} (hC : ∀ n : Fin 4, Cval P n = Lval * kToE (rCoeff P n)) :
    let Bplus : LayerFrac K := algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K)
      (MvPolynomial.aeval (fun v : Vertex 4 ↦
        if hv : Cube.weight v ≤ 2 then
          MvPolynomial.X ⟨Cube.weight v + 1, by omega⟩
        else 0) (lowPart P))
    Bplus ≠ 0 ∧ ∀ i : Fin 5, (perturbHom (upperLow P i)).coeff 0 = MvPolynomial.C Bplus := by
  have hB_low : layerB P = MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v ≤ 2 then
        MvPolynomial.X ⟨Cube.weight v, by omega⟩
      else 0) (lowPart P) := by
    let ev : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      MvPolynomial.aeval (fun v : Vertex 4 ↦
        if hv : v = top4V then (0 : MvPolynomial (Fin 4) K)
        else MvPolynomial.X ⟨Cube.weight v, by
          have hle := Cube.CountingCompletion.weight_le v
          have h4 : Cube.weight v ≠ 4 := fun h ↦ hv ((weight_eq_four_iff v).mp h)
          omega⟩)
    have hB1 : layerB P = ev P := (eval_layerB_eq P hQ).symm
    conv_lhs => rw [hB1, eq_topSlope_add_topFree hQ]
    rw [map_add, map_mul, aeval_X,
      dite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_mul, zero_add]
    rw [topFree_eq_split hQ, map_add, map_add]
    have htri2 : ev (∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0) = 0 := by
      rw [map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs <;> simp [hs]
    have hsumC : ∑ n : Fin 4, Cpoly P n = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) K) (LayerFrac K)
      rw [map_zero, map_sum]
      have h1 : (∑ n : Fin 4, algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (Cpoly P n)) =
          ∑ n : Fin 4, Lval * kToE (rCoeff P n) :=
        Finset.sum_congr rfl fun n _ ↦ by rw [algebraMap_Cpoly, hC n]
      rw [h1, ← Finset.mul_sum, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero, mul_zero]
    let unshift : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      MvPolynomial.aeval (fun k : Fin 4 ↦
        if hk : 0 < k.1 then MvPolynomial.X ⟨k.1 - 1, by omega⟩ else 0)
    have hunshift_Cpoly : ∀ n : Fin 4, unshift (Cpoly P n) = ev (tripleLin P n) := by
      intro n
      simp only [Cpoly, tripleLin, map_add, map_sum]
      have h0 : unshift (C (linCoeff P (lagW3 n))) = ev (C (linCoeff P (lagW3 n))) := by
        simp [unshift, ev]
      rw [h0]
      congr 1
      rw [lowVerts, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hle : Cube.weight v ≤ 2
      · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
        simp only [hle, dite_true, ite_true, map_mul, unshift, ev, aeval_C, algebraMap_eq, aeval_X]
        have hpos : 0 < (⟨Cube.weight v + 1, by omega⟩ : Fin 4).1 := by simp
        simp [hvne, hpos]
      · simp [hle]
    have htri1 : ev (∑ n : Fin 4, X (lagW3 n) * tripleLin P n) = 0 := by
      rw [map_sum]
      have hX3 : ∀ n : Fin 4, ev (X (lagW3 n)) = MvPolynomial.X 3 := by
        intro n
        simp only [ev, aeval_X, lagW3_ne_top4V n, dite_false]
        congr 1; ext; exact weight_lagW3 n
      calc (∑ n : Fin 4, ev (X (lagW3 n) * tripleLin P n))
          = MvPolynomial.X 3 * (∑ n : Fin 4, ev (tripleLin P n)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ by rw [map_mul, hX3 n]
        _ = MvPolynomial.X 3 * unshift (∑ n : Fin 4, Cpoly P n) := by
            rw [map_sum]; congr 1
            refine Finset.sum_congr rfl fun n _ ↦ (hunshift_Cpoly n).symm
        _ = 0 := by rw [hsumC, map_zero, mul_zero]
    rw [htri1, htri2, add_zero, add_zero]
    refine algHom_congr_of_vars fun v hv ↦ ?_
    have hle : Cube.weight v ≤ 2 := (Finset.mem_filter.mp (lowPart_vars_subset' P hv)).2
    have hvne : v ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
    simp [ev, hle, hvne]
  let shift3 : Fin 4 → MvPolynomial (Fin 4) K := fun k ↦
    if hk : k.1 < 3 then MvPolynomial.X ⟨k.1 + 1, by omega⟩ else 0
  have hB_vars : ∀ k ∈ (layerB P).vars, k.1 < 3 := by
    intro k hk
    rw [hB_low] at hk
    have hsub := vars_aeval_subset'' _ (lowPart P) hk
    obtain ⟨v, _, hkv⟩ := Finset.mem_biUnion.mp hsub
    split_ifs at hkv with hle
    · rw [vars_X, Finset.mem_singleton] at hkv
      subst hkv; exact Nat.lt_succ_of_le hle
    · simp [vars_0] at hkv
  have hshift_eq : MvPolynomial.aeval shift3 (layerB P) =
      MvPolynomial.aeval (fun v : Vertex 4 ↦
        if hv : Cube.weight v ≤ 2 then
          MvPolynomial.X ⟨Cube.weight v + 1, by omega⟩
        else 0) (lowPart P) := by
    rw [hB_low]
    generalize lowPart P = Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a v ih =>
      simp only [map_mul, ih]
      congr 1
      simp only [aeval_X]
      split_ifs with hle
      · rw [aeval_X]
        have hlt : (⟨Cube.weight v, by omega⟩ : Fin 4).1 < 3 := by simp; omega
        simp [shift3, hlt]
      · simp
  have hshift_ne : MvPolynomial.aeval shift3 (layerB P) ≠ 0 := by
    intro h0
    let unshift3 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      MvPolynomial.aeval (fun k : Fin 4 ↦
        if hk : 0 < k.1 then MvPolynomial.X ⟨k.1 - 1, by omega⟩ else 0)
    have hretract : unshift3 (MvPolynomial.aeval shift3 (layerB P)) = layerB P := by
      change (unshift3.comp (MvPolynomial.aeval shift3)) (layerB P) =
        AlgHom.id K (MvPolynomial (Fin 4) K) (layerB P)
      refine algHom_congr_of_vars fun k hk ↦ ?_
      have hlt := hB_vars k hk
      simp [unshift3, shift3, hlt]
    rw [h0, map_zero] at hretract
    exact hB hretract.symm
  refine ⟨?_, ?_⟩
  · rw [← hshift_eq]
    intro h0
    exact hshift_ne ((IsFractionRing.injective (MvPolynomial (Fin 4) K) (LayerFrac K)) (by rwa [map_zero]))
  · intro i
    rw [coeff_zero_perturbHom]
    congr 2
    rw [upperLow]
    have hsub : (lowPart P).vars ⊆ lowVerts := lowPart_vars_subset' P
    generalize lowPart P = Q at hsub ⊢
    refine algHom_congr_of_vars (φ := (MvPolynomial.rename _).comp (MvPolynomial.aeval (upperInitVec i)))
      (p := Q) fun v hv ↦ ?_
    have hle : Cube.weight v ≤ 2 := (Finset.mem_filter.mp (hsub hv)).2
    simp only [AlgHom.comp_apply, aeval_X, upperInitVec, hle, dite_true, rename_X]
    congr 1; ext; exact weight_upperInit i v hle

end Perturbation

section MainZ1

variable {K : Type*} [Field K] [CharZero K]

/-- Kernel classification for the 5 linear forms `aForm P i` over `LayerFrac K`. -/
private theorem aVec_kernel_isHighKernel (P : MvPolynomial (Vertex 4) K)
    {lam : Fin 5 → LayerFrac K} (hsum : ∑ i : Fin 5, lam i • aVec P i = 0) :
    IsHighKernel (fun n ↦ kToE (rCoeff P n)) lam := by
  intro i j hij
  have hne : i ≠ j := ne_of_lt hij
  have h1 := congrFun hsum (missPair i j hne)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  have h2 : ∑ l : Fin 5, lam l * aVec P l (missPair i j hne) =
      lam i * kToE (rCoeff P (dIdx i j)) + lam j * kToE (rCoeff P (dIdx j i)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj_mem]
    have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, lam l * aVec P l (missPair i j hne) = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      rw [aVec, coeff_aForm_of_val_true P l (missPair_val_of_ne hne hli hlj), mul_zero]
    rw [hrest, add_zero, aVec, aVec, coeff_aForm_missPair P hne,
      missPair_symm hne, coeff_aForm_missPair P hne.symm]
  rw [h2] at h1
  exact h1

/-- Pairwise linear independence of `aForm P i` and `aForm P j` (`i ≠ j`). -/
private theorem aForm_not_dvd_of_ne (P : MvPolynomial (Vertex 4) K) (hQ : IsQuadric P)
    (hA : layerA P = 0) (hr : ∃ n : Fin 4, rCoeff P n ≠ 0) {i j : Fin 5} (hij : i ≠ j) :
    ¬ aForm P i ∣ aForm P j := by
  obtain ⟨n₀, hn₀⟩ := hr
  have hrE : ∃ n : Fin 4, kToE (rCoeff P n) ≠ 0 := ⟨n₀, mt (kToE_eq_zero_iff _).mp hn₀⟩
  have hrE_sum : ∑ n : Fin 4, kToE (rCoeff P n) = 0 := by
    rw [← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  have ha_prime : ∀ m, Prime (aForm P m) := fun m ↦ by
    refine prime_of_totalDegree_le_one (aForm_totalDegree_le P m)
      (y := missPair m (m.succAbove n₀) (Fin.succAbove_ne m n₀).symm) ?_
    rw [coeff_aForm_missPair P (Fin.succAbove_ne m n₀).symm, dIdx_succAbove]
    exact mt (kToE_eq_zero_iff _).mp hn₀
  intro hdvd
  obtain ⟨c, _, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one (ha_prime i) (aForm_totalDegree_le P i)
    (aForm_totalDegree_le P j) (ha_prime j).ne_zero hdvd
  let lam : Fin 5 → LayerFrac K := fun l ↦ if l = j then 1 else if l = i then -c else 0
  have hrel : ∑ l : Fin 5, lam l • aVec P l = 0 := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have h2 : ∑ l : Fin 5, lam l * aVec P l w = aVec P j w - c * aVec P i w := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hrest : ∑ l ∈ (Finset.univ.erase j).erase i, lam l * aVec P l w = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          simp [lam, (Finset.mem_erase.mp hl).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
      rw [hrest, add_zero]
      simp [lam, hij]; ring
    rw [h2, aVec, aVec, hc, coeff_C_mul, sub_self]
  have hker := aVec_kernel_isHighKernel P hrel
  have hlam0 := highKernel_pair_indep hrE hrE_sum hker (a := i) (b := j)
    (fun l hli hlj ↦ by simp [lam, hli, hlj])
  have hj1 : lam j = 1 := by simp [lam]
  rw [hlam0] at hj1
  exact zero_ne_one hj1

/-- Every cleared denominator `Dpoly P i` is nonzero under the 5-way kernel classification. -/
private theorem zeroLayer_Dpoly_ne_zero (P : MvPolynomial (Vertex 4) K)
    (hrE : ∃ n : Fin 4, kToE (rCoeff P n) ≠ 0)
    (hker_eval : ∀ (F : MvPolynomial (Fin 5) (LayerFrac K)),
      MvPolynomial.aeval (aForm P) F = 0 →
      ∀ w : Fin 5 → LayerFrac K,
        (∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∑ i : Fin 5, lam i * w i = 0) →
        MvPolynomial.eval w F = 0)
    (hcase :
      (∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) → lam = 0) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![ρ, -ρ, ρ, -ρ] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![c, -c, c, -c, c]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![ρ, -ρ, 0, 0] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![c, -c, c, 0, 0]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![0, ρ, -ρ, 0] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![0, c, -c, c, 0]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![0, 0, ρ, -ρ] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![0, 0, c, -c, c])) :
    ∀ i : Fin 5, Dpoly P i ≠ 0 := by
  set rE : Fin 4 → LayerFrac K := fun n ↦ kToE (rCoeff P n)
  intro i h0
  rw [Dpoly_eq_aeval] at h0
  rcases hcase with hind | ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩ |
    ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩
  · obtain ⟨n₀, hn₀⟩ := hrE
    let a := i.succAbove n₀
    have hai : a ≠ i := Fin.succAbove_ne i n₀
    let w : Fin 5 → LayerFrac K := fun l ↦ if l = a then 0 else 1
    have hev := hker_eval _ h0 w (fun lam hsum ↦ by rw [hind lam hsum]; simp)
    rw [eval_Dform_one_zero rE hai w (by simp [w]), dIdx_succAbove] at hev
    have hp : (∏ l ∈ (Finset.univ.erase i).erase a, w l) = 1 :=
      Finset.prod_eq_one fun l hl ↦ by simp [w, (Finset.mem_erase.mp hl).1]
    rw [hp, mul_one] at hev
    exact hn₀ hev
  · have htest : ∀ w : Fin 5 → LayerFrac K, w 0 - w 1 + w 2 - w 3 + w 4 = 0 →
        MvPolynomial.eval w (Dform rE i) = 0 := fun w hw ↦
      hker_eval _ h0 w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
    fin_cases i <;> dsimp only at htest
    · have h1 : MvPolynomial.eval ![1, 0, 1, 1, -1] (Dform rE 0) = 0 := htest _ (by norm_num)
      rw [eval_Dform_0, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![0, 1, 1, 1, 1] (Dform rE 1) = 0 := htest _ (by norm_num)
      rw [eval_Dform_1, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![0, 1, 1, 1, 1] (Dform rE 2) = 0 := htest _ (by norm_num)
      rw [eval_Dform_2, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![0, 1, 1, 1, 1] (Dform rE 3) = 0 := htest _ (by norm_num)
      rw [eval_Dform_3, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![0, 1, 1, 1, 1] (Dform rE 4) = 0 := htest _ (by norm_num)
      rw [eval_Dform_4, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
  · have htest : ∀ w : Fin 5 → LayerFrac K, w 0 - w 1 + w 2 = 0 →
        MvPolynomial.eval w (Dform rE i) = 0 := fun w hw ↦
      hker_eval _ h0 w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
    fin_cases i <;> dsimp only at htest
    · have h1 : MvPolynomial.eval ![1, 2, 1, 1, 1] (Dform rE 0) = 0 := htest _ (by norm_num)
      rw [eval_Dform_0, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![1, 3, 2, 1, 1] (Dform rE 1) = 0 := htest _ (by norm_num)
      rw [eval_Dform_1, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![1, 2, 1, 1, 1] (Dform rE 2) = 0 := htest _ (by norm_num)
      rw [eval_Dform_2, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![1, 2, 1, 1, 1] (Dform rE 3) = 0 := htest _ (by norm_num)
      rw [eval_Dform_3, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![1, 2, 1, 1, 1] (Dform rE 4) = 0 := htest _ (by norm_num)
      rw [eval_Dform_4, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
  · have htest : ∀ w : Fin 5 → LayerFrac K, w 1 - w 2 + w 3 = 0 →
        MvPolynomial.eval w (Dform rE i) = 0 := fun w hw ↦
      hker_eval _ h0 w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
    fin_cases i <;> dsimp only at htest
    · have h1 : MvPolynomial.eval ![1, 1, 2, 1, 1] (Dform rE 0) = 0 := htest _ (by norm_num)
      rw [eval_Dform_0, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![1, 1, 2, 1, 1] (Dform rE 1) = 0 := htest _ (by norm_num)
      rw [eval_Dform_1, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![1, 1, 3, 2, 1] (Dform rE 2) = 0 := htest _ (by norm_num)
      rw [eval_Dform_2, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![1, 1, 2, 1, 1] (Dform rE 3) = 0 := htest _ (by norm_num)
      rw [eval_Dform_3, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![1, 1, 2, 1, 1] (Dform rE 4) = 0 := htest _ (by norm_num)
      rw [eval_Dform_4, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
  · have htest : ∀ w : Fin 5 → LayerFrac K, w 2 - w 3 + w 4 = 0 →
        MvPolynomial.eval w (Dform rE i) = 0 := fun w hw ↦
      hker_eval _ h0 w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
    fin_cases i <;> dsimp only at htest
    · have h1 : MvPolynomial.eval ![1, 1, 1, 2, 1] (Dform rE 0) = 0 := htest _ (by norm_num)
      rw [eval_Dform_0, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![1, 1, 1, 2, 1] (Dform rE 1) = 0 := htest _ (by norm_num)
      rw [eval_Dform_1, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![1, 1, 1, 2, 1] (Dform rE 2) = 0 := htest _ (by norm_num)
      rw [eval_Dform_2, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination -h1)
    · have h1 : MvPolynomial.eval ![1, 1, 1, 3, 2] (Dform rE 3) = 0 := htest _ (by norm_num)
      rw [eval_Dform_3, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)
    · have h1 : MvPolynomial.eval ![1, 1, 1, 2, 1] (Dform rE 4) = 0 := htest _ (by norm_num)
      rw [eval_Dform_4, hrEq] at h1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
      exact hρ (by linear_combination h1)

/-- UFD pole removal in `DevPoly K`: any coprime common denominator `Fden` of `Rnum i / Dpoly P i`
must be a unit in `DevPoly K`. -/
private theorem zeroLayer_Fden_isUnit (P : MvPolynomial (Vertex 4) K)
    (hQ : IsQuadric P) (hA : layerA P = 0) (hr : ∃ n : Fin 4, rCoeff P n ≠ 0)
    (Rnum : Fin 5 → DevPoly K) (Fnum Fden : DevPoly K) (hFden_ne : Fden ≠ 0)
    (hRF : ∀ i : Fin 5, Rnum i * Fden = Fnum * Dpoly P i)
    (hcop : ∀ p : DevPoly K, Prime p → p ∣ Fnum → p ∣ Fden → False)
    (hcase :
      (∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) → lam = 0) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![ρ, -ρ, ρ, -ρ] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![c, -c, c, -c, c]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![ρ, -ρ, 0, 0] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![c, -c, c, 0, 0]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![0, ρ, -ρ, 0] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![0, c, -c, c, 0]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ (fun n ↦ kToE (rCoeff P n)) = ![0, 0, ρ, -ρ] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![0, 0, c, -c, c])) :
    IsUnit Fden := by
  set rE : Fin 4 → LayerFrac K := fun n ↦ kToE (rCoeff P n)
  have hrE : ∃ n : Fin 4, rE n ≠ 0 := by
    obtain ⟨n₀, hn₀⟩ := hr; exact ⟨n₀, mt (kToE_eq_zero_iff _).mp hn₀⟩
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  have ha_prime : ∀ j : Fin 5, Prime (aForm P j) := by
    intro j
    obtain ⟨n₀, hn₀⟩ := hr
    refine prime_of_totalDegree_le_one (aForm_totalDegree_le P j)
      (y := missPair j (j.succAbove n₀) (Fin.succAbove_ne j n₀).symm) ?_
    rw [coeff_aForm_missPair P (Fin.succAbove_ne j n₀).symm, dIdx_succAbove]
    exact mt (kToE_eq_zero_iff _).mp hn₀
  by_contra hnu
  obtain ⟨fs, hfs_prime, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors Fden hFden_ne
  have hfs_ne : fs ≠ 0 := fun h0 ↦
    hnu (by rw [h0, Multiset.prod_zero] at hfs_assoc; exact hfs_assoc.isUnit_iff.mp isUnit_one)
  obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hfs_ne
  have hp_prime : Prime p := hfs_prime p hp_mem
  have hp_Fden : p ∣ Fden := hfs_assoc.dvd_iff_dvd_right.mp (Multiset.dvd_prod hp_mem)
  have hp_not_Fnum : ¬ p ∣ Fnum := fun hpf ↦ hcop p hp_prime hpf hp_Fden
  have hp_D : ∀ i : Fin 5, p ∣ Dpoly P i := by
    intro i
    have hd : p ∣ Fnum * Dpoly P i := by rw [← hRF i]; exact dvd_mul_of_dvd_right hp_Fden _
    exact (hp_prime.dvd_or_dvd hd).resolve_left hp_not_Fnum
  by_cases ha_dvd : ∃ j : Fin 5, p ∣ aForm P j
  · obtain ⟨j, hpj⟩ := ha_dvd
    have hpa : Associated p (aForm P j) :=
      hp_prime.irreducible.associated_of_dvd (ha_prime j).irreducible hpj
    have haj_D : ∀ i : Fin 5, aForm P j ∣ Dpoly P i := fun i ↦ hpa.dvd_iff_dvd_left.mp (hp_D i)
    by_cases hact : ∃ i : Fin 5, i ≠ j ∧ rE (dIdx i j) ≠ 0
    · obtain ⟨i, hij, hrij⟩ := hact
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      have hDsplit : Dpoly P i =
          MvPolynomial.C (rE (dIdx i j)) * (∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) +
          ∑ k ∈ (Finset.univ.erase i).erase j,
            MvPolynomial.C (rE (dIdx i k)) * ∏ l ∈ (Finset.univ.erase i).erase k, aForm P l :=
        (Finset.add_sum_erase _ _ hj_mem).symm
      have htail_dvd : aForm P j ∣ ∑ k ∈ (Finset.univ.erase i).erase j,
          MvPolynomial.C (rE (dIdx i k)) * ∏ l ∈ (Finset.univ.erase i).erase k, aForm P l :=
        Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hk).1, hj_mem⟩)) _
      have hterm_dvd : aForm P j ∣
          MvPolynomial.C (rE (dIdx i j)) * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
        have := dvd_sub (haj_D i) htail_dvd; rwa [hDsplit, add_sub_cancel_right] at this
      have hunit_r : IsUnit (MvPolynomial.C (rE (dIdx i j)) : DevPoly K) :=
        isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (rE (dIdx i j))⁻¹, by rw [← map_mul, mul_inv_cancel₀ hrij, map_one]⟩
      have hprod_dvd : aForm P j ∣ ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l :=
        ((ha_prime j).dvd_or_dvd hterm_dvd).resolve_left fun h0 ↦
          (ha_prime j).not_isUnit (isUnit_of_dvd_unit h0 hunit_r)
      obtain ⟨l, hl_mem, hjl⟩ := ((ha_prime j).dvd_finsetProd_iff (aForm P)).mp hprod_dvd
      exact aForm_not_dvd_of_ne P hQ hA hr (Ne.symm (Finset.mem_erase.mp hl_mem).1) hjl
    · push Not at hact
      obtain ⟨q, hq⟩ := haj_D j
      have heval_zero : ∀ w : Fin 5 → LayerFrac K,
          (∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
            ∑ i : Fin 5, lam i * w i = 0) →
          w j = 0 → MvPolynomial.eval w (Dform rE j) = 0 := by
        intro w hann hwj
        obtain ⟨v, hv⟩ := exists_eval_eq_of_annihilator (aVec P) w hann
        have hev_a : ∀ i : Fin 5, MvPolynomial.eval v (aForm P i) = w i := by
          intro i; rw [aForm_eq_sum_aVec, map_sum]; simp only [map_mul, eval_C, eval_X]; exact hv i
        have hcomp : MvPolynomial.eval v (Dpoly P j) = MvPolynomial.eval w (Dform rE j) := by
          rw [Dpoly_eq_aeval]
          generalize Dform rE j = F
          induction F using MvPolynomial.induction_on with
          | C c => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | mul_X a l ih => simp only [map_mul, aeval_X, eval_X, ih, hev_a l]
        rw [← hcomp, hq, map_mul, hev_a j, hwj, zero_mul]
      rcases hcase with hind | ⟨ρ, hρ, hrEq, _⟩ |
        ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩
      · obtain ⟨n₀, hn₀⟩ := hrE
        let a := j.succAbove n₀
        have haj : a ≠ j := Fin.succAbove_ne j n₀
        let w : Fin 5 → LayerFrac K := fun l ↦ if l = j ∨ l = a then 0 else 1
        have h1 := heval_zero w (fun lam hsum ↦ by rw [hind lam hsum]; simp) (by simp [w])
        rw [eval_Dform_one_zero rE haj w (by simp [w]), dIdx_succAbove] at h1
        have hp : (∏ l ∈ (Finset.univ.erase j).erase a, w l) = 1 :=
          Finset.prod_eq_one fun l hl ↦ by
            simp [w, (Finset.mem_erase.mp hl).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
        rw [hp, mul_one] at h1; exact hn₀ h1
      · have h0 : (if j = 0 then (1 : Fin 5) else 0) ≠ j := by fin_cases j <;> decide
        have hrij := hact _ h0
        rw [hrEq] at hrij
        fin_cases j <;> simp [dIdx, hρ] at hrij
      · fin_cases j
        · exact hρ (by simpa [dIdx, hrEq] using hact 1 (by decide))
        · exact hρ (by simpa [dIdx, hrEq] using hact 0 (by decide))
        · exact neg_ne_zero.mpr hρ (by simpa [dIdx, hrEq] using hact 0 (by decide))
        · have h1 := heval_zero ![1, 2, 1, 0, 1] (fun lam hsum ↦ by
            obtain ⟨c, rfl⟩ := hrel lam hsum
            simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) rfl
          change MvPolynomial.eval _ (Dform rE 3) = 0 at h1; rw [eval_Dform_3, hrEq] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          exact hρ (by linear_combination h1)
        · have h1 := heval_zero ![1, 2, 1, 1, 0] (fun lam hsum ↦ by
            obtain ⟨c, rfl⟩ := hrel lam hsum
            simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) rfl
          change MvPolynomial.eval _ (Dform rE 4) = 0 at h1; rw [eval_Dform_4, hrEq] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          exact hρ (by linear_combination h1)
      · fin_cases j
        · have h1 := heval_zero ![0, 1, 2, 1, 1] (fun lam hsum ↦ by
            obtain ⟨c, rfl⟩ := hrel lam hsum
            simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) rfl
          change MvPolynomial.eval _ (Dform rE 0) = 0 at h1; rw [eval_Dform_0, hrEq] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          exact hρ (by linear_combination -h1)
        · exact hρ (by simpa [dIdx, hrEq] using hact 2 (by decide))
        · exact hρ (by simpa [dIdx, hrEq] using hact 0 (by decide))
        · exact neg_ne_zero.mpr hρ (by simpa [dIdx, hrEq] using hact 0 (by decide))
        · have h1 := heval_zero ![1, 1, 2, 1, 0] (fun lam hsum ↦ by
            obtain ⟨c, rfl⟩ := hrel lam hsum
            simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) rfl
          change MvPolynomial.eval _ (Dform rE 4) = 0 at h1; rw [eval_Dform_4, hrEq] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          exact hρ (by linear_combination h1)
      · fin_cases j
        · have h1 := heval_zero ![0, 1, 1, 2, 1] (fun lam hsum ↦ by
            obtain ⟨c, rfl⟩ := hrel lam hsum
            simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) rfl
          change MvPolynomial.eval _ (Dform rE 0) = 0 at h1; rw [eval_Dform_0, hrEq] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          exact hρ (by linear_combination -h1)
        · have h1 := heval_zero ![1, 0, 1, 2, 1] (fun lam hsum ↦ by
            obtain ⟨c, rfl⟩ := hrel lam hsum
            simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring) rfl
          change MvPolynomial.eval _ (Dform rE 1) = 0 at h1; rw [eval_Dform_1, hrEq] at h1
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
          exact hρ (by linear_combination -h1)
        · exact hρ (by simpa [dIdx, hrEq] using hact 3 (by decide))
        · exact hρ (by simpa [dIdx, hrEq] using hact 0 (by decide))
        · exact neg_ne_zero.mpr hρ (by simpa [dIdx, hrEq] using hact 0 (by decide))
  · push Not at ha_dvd
    have hp_diff : ∀ k : Fin 4, rE k ≠ 0 → p ∣ aForm P k.castSucc - aForm P k.succ := by
      intro k hrk
      have hd : p ∣ MvPolynomial.C (rE k) * (aForm P k.castSucc - aForm P k.succ) *
          ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aForm P l := by
        rw [← aForm_mul_Dpoly_sub P k]
        exact dvd_sub (dvd_mul_of_dvd_right (hp_D k.castSucc) _)
          (dvd_mul_of_dvd_right (hp_D k.succ) _)
      have hnot_prod : ¬ p ∣ ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aForm P l := by
        intro hdp
        obtain ⟨l, _, hpl⟩ := (hp_prime.dvd_finsetProd_iff (aForm P)).mp hdp
        exact ha_dvd l hpl
      have h1 := (hp_prime.dvd_or_dvd hd).resolve_right hnot_prod
      have hunit_r : IsUnit (MvPolynomial.C (rE k) : DevPoly K) :=
        isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (rE k)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hrk, map_one]⟩
      exact (hp_prime.dvd_or_dvd h1).resolve_left fun h0 ↦
        hp_prime.not_isUnit (isUnit_of_dvd_unit h0 hunit_r)
    obtain ⟨k₁, k₂, hk12, hrk1, hrk2⟩ : ∃ k₁ k₂ : Fin 4, k₁ < k₂ ∧ rE k₁ ≠ 0 ∧ rE k₂ ≠ 0 := by
      obtain ⟨n₀, hn₀⟩ := hrE
      have hex2 : ∃ n₁ : Fin 4, n₁ ≠ n₀ ∧ rE n₁ ≠ 0 := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ n : Fin 4, rE n = rE n₀ := by
          rw [Finset.sum_eq_single n₀]
          · intro n _ hnn; exact hall n hnn
          · intro h; exact absurd (Finset.mem_univ n₀) h
        rw [hrE_sum] at hsum0; exact hn₀ hsum0.symm
      obtain ⟨n₁, hn10, hn₁⟩ := hex2
      rcases lt_or_gt_of_ne hn10 with hlt | hgt
      · exact ⟨n₁, n₀, hlt, hn₁, hn₀⟩
      · exact ⟨n₀, n₁, hgt, hn₀, hn₁⟩
    have hL1_deg : (aForm P k₁.castSucc - aForm P k₁.succ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (aForm_totalDegree_le P _) (aForm_totalDegree_le P _))
    have hL2_deg : (aForm P k₂.castSucc - aForm P k₂.succ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (aForm_totalDegree_le P _) (aForm_totalDegree_le P _))
    have hL1_ne : aForm P k₁.castSucc - aForm P k₁.succ ≠ 0 := fun h0 ↦
      aForm_not_dvd_of_ne P hQ hA hr (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k₁)))
        (dvd_of_eq (sub_eq_zero.mp h0))
    have hL2_ne : aForm P k₂.castSucc - aForm P k₂.succ ≠ 0 := fun h0 ↦
      aForm_not_dvd_of_ne P hQ hA hr (Fin.ne_of_lt (Fin.castSucc_lt_succ (i := k₂)))
        (dvd_of_eq (sub_eq_zero.mp h0))
    have hp_deg : p.totalDegree ≤ 1 := by
      obtain ⟨q, hq⟩ := hp_diff k₁ hrk1
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hL1_ne)
      have hmul_deg := totalDegree_mul_of_isDomain hp_prime.ne_zero hq_ne
      rw [← hq] at hmul_deg; omega
    obtain ⟨c₁, hc1_ne, hc1⟩ :=
      eq_C_mul_of_prime_dvd_deg_le_one hp_prime hp_deg hL1_deg hL1_ne (hp_diff k₁ hrk1)
    obtain ⟨c₂, hc2_ne, hc2⟩ :=
      eq_C_mul_of_prime_dvd_deg_le_one hp_prime hp_deg hL2_deg hL2_ne (hp_diff k₂ hrk2)
    let c : LayerFrac K := c₂ / c₁
    have hc_ne : c ≠ 0 := div_ne_zero hc2_ne hc1_ne
    have hrel_poly : MvPolynomial.C c * (aForm P k₁.castSucc - aForm P k₁.succ) -
        (aForm P k₂.castSucc - aForm P k₂.succ) = 0 := by
      rw [hc1, hc2, ← mul_assoc, ← map_mul, div_mul_cancel₀ c₂ hc1_ne, sub_self]
    let lam : Fin 5 → LayerFrac K := fun l ↦
      (if l = k₁.castSucc then c else 0) +
      (if l = k₁.succ then -c else 0) +
      (if l = k₂.castSucc then -1 else 0) +
      (if l = k₂.succ then 1 else 0)
    have hlam_rel : ∑ l : Fin 5, lam l • aVec P l = 0 := by
      funext w
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hsplit : ∑ l : Fin 5, lam l * aVec P l w =
          c * aVec P k₁.castSucc w - c * aVec P k₁.succ w -
            aVec P k₂.castSucc w + aVec P k₂.succ w := by
        simp only [lam, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      rw [hsplit]
      have hcoeff := congrArg (fun q : DevPoly K ↦ q.coeff (Finsupp.single w 1)) hrel_poly
      simp only [coeff_sub, coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      simp only [aVec]; linear_combination hcoeff
    have hker := aVec_kernel_isHighKernel P hlam_rel
    have hlam_k1 : lam k₁.castSucc = c := by
      have h1 : k₁.castSucc ≠ k₁.succ := by intro h; have := congrArg Fin.val h; simp at this
      have h2 : k₁.castSucc ≠ k₂.castSucc := fun h ↦ ne_of_lt hk12 (Fin.castSucc_inj.mp h)
      have h3 : k₁.castSucc ≠ k₂.succ := by intro h; have := congrArg Fin.val h; simp at this; omega
      simp [lam, h1, h2, h3]
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hc_ne (by rw [← hlam_k1, h0]; rfl)
    have hlam_sum : ∑ l : Fin 5, lam l = 0 := by
      simp only [lam, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rcases highKernel_cases hrE hrE_sum hker hlam_ne with
      ⟨_, α, _, hα, _, hlamEq⟩ | ⟨_, α, _, hα, _, hlamEq⟩ |
      ⟨_, α, _, hα, _, hlamEq⟩ | ⟨_, α, _, hα, _, hlamEq⟩
    all_goals
      rw [hlamEq, Fin.sum_univ_five] at hlam_sum
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlam_sum
      exact hα (by linear_combination hlam_sum)

/-- **Z1 exclusion**: over any field `K` of characteristic zero, an irreducible, full-support,
consistent multiaffine quadric `P` cannot satisfy `layerA P = 0`, `layerB P ≠ 0`, and
`∃ n, rCoeff P n ≠ 0`. -/
theorem zeroLayer_B_ne_zero_false {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0) (hB : layerB P ≠ 0)
    (hr : ∃ n : Fin 4, rCoeff P n ≠ 0) : False := by
  have hQ := h.isQuadric
  have hMA := multiAffine4_polyFn h.multiAffine
  have hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0 :=
    lowerA4_ne_zero_of_consistent5 hMA h.consistent
  have hcross_φ : ∀ i j : Fin 5,
      perturbHom (upperB4 (polyFn P) i) * perturbHom (upperA4 (polyFn P) j) =
      perturbHom (upperB4 (polyFn P) j) * perturbHom (upperA4 (polyFn P) i) := fun i j ↦ by
    rw [← map_mul, ← map_mul,
      sub_eq_zero.mp (crossPoly4_eq_zero_of_consistent5 hMA h.consistent i j)]
  let B0 : LayerFrac K := algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (layerB P)
  have hB0_ne : B0 ≠ 0 := fun h0 ↦
    hB ((IsFractionRing.injective (MvPolynomial (Fin 4) K) (LayerFrac K)) (by rwa [map_zero]))
  have hCB0_ne : (MvPolynomial.C B0 : DevPoly K) ≠ 0 := by simp [hB0_ne]
  let rE : Fin 4 → LayerFrac K := fun n ↦ kToE (rCoeff P n)
  let sE : Fin 4 → Fin 4 → LayerFrac K := fun a b ↦ kToE (sCoeff P a b)
  have hrE : ∃ n : Fin 4, rE n ≠ 0 := by
    obtain ⟨n₀, hn₀⟩ := hr; exact ⟨n₀, mt (kToE_eq_zero_iff _).mp hn₀⟩
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  have hsE_symm : ∀ a b, sE a b = sE b a := fun a b ↦ by simp [sE, sCoeff_symm]
  have hsE_diag : ∀ a, sE a a = 0 := fun a ↦ by simp [sE, sCoeff_self]
  have hker_eval : ∀ (F : MvPolynomial (Fin 5) (LayerFrac K)),
      MvPolynomial.aeval (aForm P) F = 0 →
      ∀ w : Fin 5 → LayerFrac K,
        (∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∑ i : Fin 5, lam i * w i = 0) →
        MvPolynomial.eval w F = 0 := by
    intro F hF w hann
    obtain ⟨v, hv⟩ := exists_eval_eq_of_annihilator (aVec P) w hann
    have hev_a : ∀ i : Fin 5, MvPolynomial.eval v (aForm P i) = w i := by
      intro i
      rw [aForm_eq_sum_aVec, map_sum]
      simp only [map_mul, eval_C, eval_X]
      exact hv i
    have hcomp : MvPolynomial.eval v (MvPolynomial.aeval (aForm P) F) = MvPolynomial.eval w F := by
      clear hF
      induction F using MvPolynomial.induction_on with
      | C c => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a i ih => simp only [map_mul, aeval_X, eval_X, ih, hev_a i]
    rw [← hcomp, hF, map_zero]
  -- Classify kernel of `aVec P`:
  have hcase :
      (∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) → lam = 0) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ rE = ![ρ, -ρ, ρ, -ρ] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![c, -c, c, -c, c]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ rE = ![ρ, -ρ, 0, 0] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![c, -c, c, 0, 0]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ rE = ![0, ρ, -ρ, 0] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![0, c, -c, c, 0]) ∨
      (∃ ρ : LayerFrac K, ρ ≠ 0 ∧ rE = ![0, 0, ρ, -ρ] ∧
        ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) →
          ∃ c : LayerFrac K, lam = ![0, 0, c, -c, c]) := by
    by_cases hind : ∀ lam : Fin 5 → LayerFrac K, (∑ i : Fin 5, lam i • aVec P i = 0) → lam = 0
    · exact Or.inl hind
    · push Not at hind
      obtain ⟨lam₀, hsum₀, hlam₀⟩ := hind
      rcases highKernel_cases hrE hrE_sum (aVec_kernel_isHighKernel P hsum₀) hlam₀ with
        ⟨ρ, _, hρ, _, hrEq, _⟩ | ⟨ρ, _, hρ, _, hrEq, _⟩ |
        ⟨ρ, _, hρ, _, hrEq, _⟩ | ⟨ρ, _, hρ, _, hrEq, _⟩
      · right; left; refine ⟨ρ, hρ, hrEq, fun lam hsum ↦ ?_⟩
        by_cases h0 : lam = 0
        · exact ⟨0, by rw [h0]; funext i; fin_cases i <;> simp⟩
        · rcases highKernel_cases hrE hrE_sum (aVec_kernel_isHighKernel P hsum) h0 with
            ⟨_, c, _, _, _, hlam⟩ | ⟨_, _, _, _, hrEq', _⟩ | ⟨_, _, _, _, hrEq', _⟩ | ⟨_, _, _, _, hrEq', _⟩
          · exact ⟨c, hlam⟩
          · exact absurd (by simpa using congrFun (hrEq.symm.trans hrEq') 2) hρ
          · exact absurd (by simpa using congrFun (hrEq.symm.trans hrEq') 0) hρ
          · exact absurd (by simpa using congrFun (hrEq.symm.trans hrEq') 0) hρ
      · right; right; left; refine ⟨ρ, hρ, hrEq, fun lam hsum ↦ ?_⟩
        by_cases h0 : lam = 0
        · exact ⟨0, by rw [h0]; funext i; fin_cases i <;> simp⟩
        · rcases highKernel_cases hrE hrE_sum (aVec_kernel_isHighKernel P hsum) h0 with
            ⟨ρ', _, hρ', _, hrEq', _⟩ | ⟨_, c, _, _, _, hlam⟩ | ⟨_, _, _, _, hrEq', _⟩ | ⟨_, _, _, _, hrEq', _⟩
          · exact absurd (by simpa using congrFun (hrEq'.symm.trans hrEq) 2) hρ'
          · exact ⟨c, hlam⟩
          · exact absurd (by simpa using congrFun (hrEq.symm.trans hrEq') 0) hρ
          · exact absurd (by simpa using congrFun (hrEq.symm.trans hrEq') 0) hρ
      · right; right; right; left; refine ⟨ρ, hρ, hrEq, fun lam hsum ↦ ?_⟩
        by_cases h0 : lam = 0
        · exact ⟨0, by rw [h0]; funext i; fin_cases i <;> simp⟩
        · rcases highKernel_cases hrE hrE_sum (aVec_kernel_isHighKernel P hsum) h0 with
            ⟨ρ', _, hρ', _, hrEq', _⟩ | ⟨ρ', _, hρ', _, hrEq', _⟩ | ⟨_, c, _, _, _, hlam⟩ | ⟨_, _, _, _, hrEq', _⟩
          · exact absurd (by simpa using congrFun (hrEq'.symm.trans hrEq) 0) hρ'
          · exact absurd (by simpa using congrFun (hrEq'.symm.trans hrEq) 0) hρ'
          · exact ⟨c, hlam⟩
          · exact absurd (by simpa using congrFun (hrEq.symm.trans hrEq') 1) hρ
      · right; right; right; right; refine ⟨ρ, hρ, hrEq, fun lam hsum ↦ ?_⟩
        by_cases h0 : lam = 0
        · exact ⟨0, by rw [h0]; funext i; fin_cases i <;> simp⟩
        · rcases highKernel_cases hrE hrE_sum (aVec_kernel_isHighKernel P hsum) h0 with
            ⟨ρ', _, hρ', _, hrEq', _⟩ | ⟨ρ', _, hρ', _, hrEq', _⟩ | ⟨ρ', _, hρ', _, hrEq', _⟩ | ⟨_, c, _, _, _, hlam⟩
          · exact absurd (by simpa using congrFun (hrEq'.symm.trans hrEq) 0) hρ'
          · exact absurd (by simpa using congrFun (hrEq'.symm.trans hrEq) 0) hρ'
          · exact absurd (by simpa using congrFun (hrEq'.symm.trans hrEq) 1) hρ'
          · exact ⟨c, hlam⟩
  -- Step 1: `coeff 5` kills all `sCoeff P a b = 0`!
  have hND : ∀ i j : Fin 5, Npoly P i * Dpoly P j = Npoly P j * Dpoly P i := by
    intro i j
    have h5 := congrArg (fun p : Polynomial (DevPoly K) ↦ p.coeff 5) (hcross_φ i j)
    have hAi := perturbHom_upperA4_coeffs P hQ hA hLne i
    have hAj := perturbHom_upperA4_coeffs P hQ hA hLne j
    have hBi := perturbHom_upperB4_coeff_two P hQ hA hLne i
    have hBj := perturbHom_upperB4_coeff_two P hQ hA hLne j
    rw [show (5 : ℕ) = 2 + 3 from rfl, coeff_mul_of_low_zero hBi.1 hAj.1,
      coeff_mul_of_low_zero hBj.1 hAi.1, hBi.2, hBj.2, hAi.2.1, hAj.2.1] at h5
    have hfac : (-(MvPolynomial.C B0 ^ 3)) * (Npoly P i * Dpoly P j - Npoly P j * Dpoly P i) = 0 := by
      linear_combination h5
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 3 hCB0_ne)))
  have hs_zero : ∀ a b : Fin 4, sCoeff P a b = 0 := by
    have hND_form : ∀ i j : Fin 5,
        MvPolynomial.aeval (aForm P) (Nform sE i * Dform rE j - Nform sE j * Dform rE i) = 0 := by
      intro i j
      rw [map_sub, map_mul, map_mul, ← Npoly_eq_aeval, ← Npoly_eq_aeval,
        ← Dpoly_eq_aeval, ← Dpoly_eq_aeval, hND i j, sub_self]
    have hsE_zero : ∀ a b : Fin 4, sE a b = 0 := by
      rcases hcase with hind | ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩ |
        ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩
      · refine kill_s_indep hrE hsE_symm hsE_diag fun i j w ↦ sub_eq_zero.mp ?_
        have := hker_eval _ (hND_form i j) w (fun lam hsum ↦ by rw [hind lam hsum]; simp)
        simpa [map_sub, map_mul] using this
      · refine kill_s_C5 hρ hrEq hsE_symm hsE_diag fun i j w hw ↦ sub_eq_zero.mp ?_
        have := hker_eval _ (hND_form i j) w fun lam hsum ↦ by
          obtain ⟨c, rfl⟩ := hrel lam hsum
          simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination c * hw
        simpa [map_sub, map_mul] using this
      · refine kill_s_C012 hρ hrEq hsE_symm hsE_diag fun i j w hw ↦ sub_eq_zero.mp ?_
        have := hker_eval _ (hND_form i j) w fun lam hsum ↦ by
          obtain ⟨c, rfl⟩ := hrel lam hsum
          simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination c * hw
        simpa [map_sub, map_mul] using this
      · refine kill_s_C123 hρ hrEq hsE_symm hsE_diag fun i j w hw ↦ sub_eq_zero.mp ?_
        have := hker_eval _ (hND_form i j) w fun lam hsum ↦ by
          obtain ⟨c, rfl⟩ := hrel lam hsum
          simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination c * hw
        simpa [map_sub, map_mul] using this
      · refine kill_s_C234 hρ hrEq hsE_symm hsE_diag fun i j w hw ↦ sub_eq_zero.mp ?_
        have := hker_eval _ (hND_form i j) w fun lam hsum ↦ by
          obtain ⟨c, rfl⟩ := hrel lam hsum
          simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          linear_combination c * hw
        simpa [map_sub, map_mul] using this
    exact fun a b ↦ (kToE_eq_zero_iff _).mp (hsE_zero a b)
  -- Step 2: `coeff 6` gives `Cval P n = Lval * rE n`!
  have hMD : ∀ i j : Fin 5, Mpoly P i * Dpoly P j = Mpoly P j * Dpoly P i := by
    intro i j
    have h6 := congrArg (fun p : Polynomial (DevPoly K) ↦ p.coeff 6) (hcross_φ i j)
    have hAi := perturbHom_upperA4_coeffs P hQ hA hLne i
    have hAj := perturbHom_upperA4_coeffs P hQ hA hLne j
    have hBi := perturbHom_upperB4_coeffs_of_s_zero P hQ hA hLne hs_zero i
    have hBj := perturbHom_upperB4_coeffs_of_s_zero P hQ hA hLne hs_zero j
    rw [show (6 : ℕ) = 3 + 3 from rfl, coeff_mul_of_low_zero hBi.1 hAj.1,
      coeff_mul_of_low_zero hBj.1 hAi.1, hBi.2.1, hBj.2.1, hAi.2.1, hAj.2.1] at h6
    have hfac : (MvPolynomial.C B0 ^ 2) * (Mpoly P i * Dpoly P j - Mpoly P j * Dpoly P i) = 0 := by
      linear_combination h6
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 hCB0_ne))
  obtain ⟨Lval, hLval⟩ : ∃ Lval : LayerFrac K, ∀ n : Fin 4, Cval P n = Lval * rE n := by
    have hMD_form : ∀ i j : Fin 5,
        MvPolynomial.aeval (aForm P) (Mform (Cval P) i * Dform rE j - Mform (Cval P) j * Dform rE i) = 0 := by
      intro i j
      rw [map_sub, map_mul, map_mul, ← Mpoly_eq_aeval, ← Mpoly_eq_aeval,
        ← Dpoly_eq_aeval, ← Dpoly_eq_aeval, hMD i j, sub_self]
    rcases hcase with hind | ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩ |
      ⟨ρ, hρ, hrEq, hrel⟩ | ⟨ρ, hρ, hrEq, hrel⟩
    · refine prop_c_indep hrE fun i j w ↦ sub_eq_zero.mp ?_
      have := hker_eval _ (hMD_form i j) w (fun lam hsum ↦ by rw [hind lam hsum]; simp)
      simpa [map_sub, map_mul] using this
    · refine prop_c_C5 hρ hrEq fun i j w hw ↦ sub_eq_zero.mp ?_
      have := hker_eval _ (hMD_form i j) w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
      simpa [map_sub, map_mul] using this
    · refine prop_c_C012 hρ hrEq fun i j w hw ↦ sub_eq_zero.mp ?_
      have := hker_eval _ (hMD_form i j) w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
      simpa [map_sub, map_mul] using this
    · refine prop_c_C123 hρ hrEq fun i j w hw ↦ sub_eq_zero.mp ?_
      have := hker_eval _ (hMD_form i j) w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
      simpa [map_sub, map_mul] using this
    · refine prop_c_C234 hρ hrEq fun i j w hw ↦ sub_eq_zero.mp ?_
      have := hker_eval _ (hMD_form i j) w fun lam hsum ↦ by
        obtain ⟨c, rfl⟩ := hrel lam hsum
        simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination c * hw
      simpa [map_sub, map_mul] using this
  -- Step 3: `Bplus ≠ 0` and `coeff 7` gives `Rnum i * Dpoly P j = Rnum j * Dpoly P i`!
  obtain ⟨hBplus_ne, hupperLow_c0⟩ := layerB_eq_lowPart_and_Bplus_ne_zero P hQ hA hB hs_zero hLval
  let Bplus : LayerFrac K := algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K)
    (MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v ≤ 2 then
        MvPolynomial.X ⟨Cube.weight v + 1, by omega⟩
      else 0) (lowPart P))
  let eta : LayerFrac K := Bplus / B0
  have heta_ne : eta ≠ 0 := div_ne_zero hBplus_ne hB0_ne
  let Rnum : Fin 5 → DevPoly K := fun i ↦
    MvPolynomial.C eta * (∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i, cForm P i j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l
  have hRD : ∀ i j : Fin 5, Rnum i * Dpoly P j = Rnum j * Dpoly P i := by
    intro i j
    let G : Fin 5 → Polynomial (DevPoly K) := fun m ↦
      perturbHom (upperB4 (polyFn P) m) -
        Polynomial.C (MvPolynomial.C Lval) * perturbHom (upperA4 (polyFn P) m)
    have hG_cross : G i * perturbHom (upperA4 (polyFn P) j) =
        G j * perturbHom (upperA4 (polyFn P) i) := by
      dsimp only [G]
      exact poly_sub_mul_cross (R := Polynomial (DevPoly K)) (hcross_φ i j)
    have hG_low : ∀ m : Fin 5, ∀ d < 4, (G m).coeff d = 0 := by
      intro m d hd
      have hAm := perturbHom_upperA4_coeffs P hQ hA hLne m
      have hBm := perturbHom_upperB4_coeffs_of_s_zero P hQ hA hLne hs_zero m
      simp only [G, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hd3 : d < 3
      · rw [hBm.1 d hd3, hAm.1 d hd3, mul_zero, sub_zero]
      · have hd_eq : d = 3 := by omega
        subst hd_eq
        rw [hBm.2.1, hAm.2.1]
        have hML : Mpoly P m = MvPolynomial.C Lval * Dpoly P m := by
          rw [Mpoly, Dpoly, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [hLval (dIdx m k), map_mul]; ring
        rw [hML]; ring
    have hG_4 : ∀ m : Fin 5, (G m).coeff 4 = MvPolynomial.C B0 * Rnum m := by
      intro m
      have hAm := perturbHom_upperA4_coeffs P hQ hA hLne m
      have hBm := perturbHom_upperB4_coeffs_of_s_zero P hQ hA hLne hs_zero m
      simp only [G, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hBm.2.2, hAm.2.2, hupperLow_c0 m]
      have hcancel : (∑ k ∈ Finset.univ.erase m,
          (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 1 +
            cForm P m k * MvPolynomial.C B0) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
          MvPolynomial.C Lval * (∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 1 *
              ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) =
          MvPolynomial.C B0 * ∑ k ∈ Finset.univ.erase m,
            cForm P m k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hLval (dIdx m k), map_mul]; ring
      have hB0_eta : (MvPolynomial.C B0 : DevPoly K) * MvPolynomial.C eta = MvPolynomial.C Bplus := by
        rw [← map_mul]; congr 1; exact mul_div_cancel₀ Bplus hB0_ne
      calc MvPolynomial.C Bplus * (∏ l ∈ Finset.univ.erase m, aForm P l) -
            (∑ k ∈ Finset.univ.erase m,
              (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 1 +
                cForm P m k * MvPolynomial.C B0) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
            MvPolynomial.C Lval * -∑ k ∈ Finset.univ.erase m,
              MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 1 *
                ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l
          = MvPolynomial.C Bplus * (∏ l ∈ Finset.univ.erase m, aForm P l) -
            ((∑ k ∈ Finset.univ.erase m,
              (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 1 +
                cForm P m k * MvPolynomial.C B0) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
            MvPolynomial.C Lval * ∑ k ∈ Finset.univ.erase m,
              MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 1 *
                ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) := by ring
        _ = MvPolynomial.C B0 * MvPolynomial.C eta * (∏ l ∈ Finset.univ.erase m, aForm P l) -
            MvPolynomial.C B0 * ∑ k ∈ Finset.univ.erase m,
              cForm P m k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l := by
            rw [hcancel, hB0_eta]
        _ = MvPolynomial.C B0 * Rnum m := by simp only [Rnum]; ring
    have h7 := congrArg (fun p : Polynomial (DevPoly K) ↦ p.coeff 7) hG_cross
    have hAi := perturbHom_upperA4_coeffs P hQ hA hLne i
    have hAj := perturbHom_upperA4_coeffs P hQ hA hLne j
    rw [show (7 : ℕ) = 4 + 3 from rfl, coeff_mul_of_low_zero (hG_low i) hAj.1,
      coeff_mul_of_low_zero (hG_low j) hAi.1, hG_4 i, hG_4 j, hAi.2.1, hAj.2.1] at h7
    have hfac : (-(MvPolynomial.C B0 ^ 2)) * (Rnum i * Dpoly P j - Rnum j * Dpoly P i) = 0 := by
      linear_combination h7
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (neg_ne_zero.mpr (pow_ne_zero 2 hCB0_ne)))
  -- Step 4: Every `Dpoly P i ≠ 0`!
  have hDpoly_eval_ne : ∀ i : Fin 5, Dpoly P i ≠ 0 :=
    zeroLayer_Dpoly_ne_zero P hrE hker_eval hcase
  -- Step 5: UFD pole removal in `DevPoly K`!
  obtain ⟨Fnum, Fden, hFden_ne, hRF0, hcop⟩ :=
    exists_coprime_pair (Rnum 0) (Dpoly P 0) (hDpoly_eval_ne 0)
  have hRF : ∀ i : Fin 5, Rnum i * Fden = Fnum * Dpoly P i := by
    intro i
    have h1 : (Rnum i * Fden) * Dpoly P 0 = (Fnum * Dpoly P i) * Dpoly P 0 := by
      calc Rnum i * Fden * Dpoly P 0 = (Rnum i * Dpoly P 0) * Fden := by ring
        _ = (Rnum 0 * Dpoly P i) * Fden := by rw [hRD i 0]
        _ = (Rnum 0 * Fden) * Dpoly P i := by ring
        _ = (Fnum * Dpoly P 0) * Dpoly P i := by rw [hRF0]
        _ = Fnum * Dpoly P i * Dpoly P 0 := by ring
    exact mul_right_cancel₀ (hDpoly_eval_ne 0) h1
  have ha_prime : ∀ j : Fin 5, Prime (aForm P j) := by
    intro j
    obtain ⟨n₀, hn₀⟩ := hr
    refine prime_of_totalDegree_le_one (aForm_totalDegree_le P j)
      (y := missPair j (j.succAbove n₀) (Fin.succAbove_ne j n₀).symm) ?_
    rw [coeff_aForm_missPair P (Fin.succAbove_ne j n₀).symm, dIdx_succAbove]
    exact mt (kToE_eq_zero_iff _).mp hn₀
  have hFden_unit : IsUnit Fden :=
    zeroLayer_Fden_isUnit P hQ hA hr Rnum Fnum Fden hFden_ne hRF hcop hcase
  -- Step 6: Extract homogeneous linear `F₁` with `Rnum i = F₁ * Dpoly P i`!
  obtain ⟨u, hu_ne, hFden_C⟩ : ∃ u : LayerFrac K, u ≠ 0 ∧ Fden = MvPolynomial.C u := by
    have hdeg0 : Fden.totalDegree = 0 := by
      obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hFden_unit
      have hinv_ne : inv ≠ 0 := right_ne_zero_of_mul (hinv.symm ▸ one_ne_zero)
      have hm := totalDegree_mul_of_isDomain hFden_ne hinv_ne
      rw [hinv, totalDegree_one] at hm; omega
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    exact ⟨Fden.coeff 0, fun h0 ↦ hFden_ne (by rw [hC, h0, map_zero]), hC⟩
  let F : DevPoly K := MvPolynomial.C u⁻¹ * Fnum
  have hRF_all : ∀ i : Fin 5, Rnum i = F * Dpoly P i := fun i ↦ by
    have h1 := hRF i; rw [hFden_C] at h1
    calc Rnum i = MvPolynomial.C u⁻¹ * (Rnum i * MvPolynomial.C u) := by
          rw [mul_comm (Rnum i), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_ne, map_one, one_mul]
      _ = MvPolynomial.C u⁻¹ * (Fnum * Dpoly P i) := by rw [h1]
      _ = F * Dpoly P i := by simp only [F]; ring
  let F₁ : DevPoly K := F.homogeneousComponent 1
  have hRnum_hom : ∀ i : Fin 5, (Rnum i).IsHomogeneous 4 := by
    intro i
    have hcard4 : (Finset.univ.erase i).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h1 : (MvPolynomial.C eta * ∏ l ∈ Finset.univ.erase i, aForm P l).IsHomogeneous 4 := by
      have hp := IsHomogeneous.prod (Finset.univ.erase i) (aForm P) (fun _ ↦ 1)
        (fun l _ ↦ aForm_isHomogeneous P l)
      simpa [hcard4] using (isHomogeneous_C _ _).mul hp
    have h2 : (∑ j ∈ Finset.univ.erase i,
        cForm P i j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l).IsHomogeneous 4 := by
      refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
      have hcard3 : ((Finset.univ.erase i).erase j).card = 3 := by
        rw [Finset.card_erase_of_mem hj, hcard4]
      have hp := IsHomogeneous.prod ((Finset.univ.erase i).erase j) (aForm P) (fun _ ↦ 1)
        (fun l _ ↦ aForm_isHomogeneous P l)
      simpa [hcard3] using (cForm_isHomogeneous P i j).mul hp
    exact h1.sub h2
  have hRF1 : ∀ i : Fin 5, Rnum i = F₁ * Dpoly P i := fun i ↦
    eq_homogeneousComponent_one_mul (Dpoly_isHomogeneous P i) (hRnum_hom i) (hRF_all i)
  have hF1_deg : F₁.totalDegree ≤ 1 :=
    (homogeneousComponent_isHomogeneous 1 F).totalDegree_le
  -- Step 7: Simple residues give `cForm P i j + C (rE (dIdx i j)) * F₁ = C (k i j) * aForm P j` and `∑_{j ≠ i} k i j = eta`!
  have hres : ∀ i : Fin 5, ∀ j ∈ Finset.univ.erase i,
      ∃ k : LayerFrac K, cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁ = MvPolynomial.C k * aForm P j := by
    intro i j hj
    have hrearr : MvPolynomial.C eta * (∏ l ∈ Finset.univ.erase i, aForm P l) =
        ∑ m ∈ Finset.univ.erase i,
          (cForm P i m + MvPolynomial.C (rE (dIdx i m)) * F₁) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aForm P l := by
      have h1 := hRF1 i
      simp only [Rnum, Dpoly, Finset.mul_sum] at h1
      have h2 : ∑ m ∈ Finset.univ.erase i,
          (cForm P i m + MvPolynomial.C (rE (dIdx i m)) * F₁) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aForm P l =
          (∑ m ∈ Finset.univ.erase i, cForm P i m * ∏ l ∈ (Finset.univ.erase i).erase m, aForm P l) +
          ∑ m ∈ Finset.univ.erase i, F₁ * (MvPolynomial.C (rE (dIdx i m)) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aForm P l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      rw [h2]; linear_combination h1
    have hlhs_dvd : aForm P j ∣ MvPolynomial.C eta * (∏ l ∈ Finset.univ.erase i, aForm P l) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _
    rw [← Finset.add_sum_erase _ _ hj] at hrearr
    have htail_dvd : aForm P j ∣ ∑ m ∈ (Finset.univ.erase i).erase j,
        (cForm P i m + MvPolynomial.C (rE (dIdx i m)) * F₁) *
          ∏ l ∈ (Finset.univ.erase i).erase m, aForm P l :=
      Finset.dvd_sum fun m hm ↦ dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hm).1, hj⟩)) _
    have hterm_dvd : aForm P j ∣
        (cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁) *
          ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
      have := dvd_sub (hrearr ▸ hlhs_dvd) htail_dvd; rwa [add_sub_cancel_right] at this
    have hnot_prod : ¬ aForm P j ∣ ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := fun hdp ↦ by
      obtain ⟨l, hl, hjl⟩ := ((ha_prime j).dvd_finsetProd_iff (aForm P)).mp hdp
      exact aForm_not_dvd_of_ne P hQ hA hr (Ne.symm (Finset.mem_erase.mp hl).1) hjl
    have hlin_dvd : aForm P j ∣ cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁ :=
      ((ha_prime j).dvd_or_dvd hterm_dvd).resolve_right hnot_prod
    by_cases hzero : cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁ = 0
    · exact ⟨0, by rw [hzero, map_zero, zero_mul]⟩
    · have hlhs_deg : (cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le ((cForm_isHomogeneous P i j).totalDegree_le)
          ((totalDegree_mul _ _).trans (by simp [totalDegree_C, hF1_deg])))
      obtain ⟨k, _, hk⟩ := eq_C_mul_of_prime_dvd_deg_le_one (ha_prime j) (aForm_totalDegree_le P j)
        hlhs_deg hzero hlin_dvd
      exact ⟨k, hk⟩
  choose kfun hkfun using hres
  have hsum_k : ∀ i : Fin 5, ∑ j ∈ Finset.univ.erase i,
      (if hj : j ∈ Finset.univ.erase i then kfun i j hj else 0) = eta := by
    intro i
    have hrearr : MvPolynomial.C eta * (∏ l ∈ Finset.univ.erase i, aForm P l) =
        MvPolynomial.C (∑ j ∈ Finset.univ.erase i,
          if hj : j ∈ Finset.univ.erase i then kfun i j hj else 0) *
          (∏ l ∈ Finset.univ.erase i, aForm P l) := by
      have h1 := hRF1 i
      simp only [Rnum, Dpoly, Finset.mul_sum] at h1
      have h2 : MvPolynomial.C eta * (∏ l ∈ Finset.univ.erase i, aForm P l) =
          ∑ j ∈ Finset.univ.erase i,
            (cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁) *
              ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
        have h3 : ∑ j ∈ Finset.univ.erase i,
            (cForm P i j + MvPolynomial.C (rE (dIdx i j)) * F₁) *
              ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l =
            (∑ j ∈ Finset.univ.erase i, cForm P i j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) +
            ∑ j ∈ Finset.univ.erase i, F₁ * (MvPolynomial.C (rE (dIdx i j)) *
              ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [h3]; linear_combination h1
      rw [h2, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [hj, dite_true]
      rw [hkfun i j hj, mul_assoc, Finset.mul_prod_erase _ _ hj]
    have hprod_ne : (∏ l ∈ Finset.univ.erase i, aForm P l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ (ha_prime l).ne_zero
    exact MvPolynomial.C_injective (R := LayerFrac K) (σ := InitialVertex 4) (mul_right_cancel₀ hprod_ne hrearr).symm
  -- Step 8: Triple coordinates kill `F₁` on all global triples and kill `kfun i j * rE (dIdx j i)`!
  have hF1_triple : ∀ (a b : Fin 5) (hab : a ≠ b),
      F₁.coeff (Finsupp.single (missPair a b hab) 1) = 0 := by
    intro a b hab
    obtain ⟨j, hja, hjb, hrj⟩ : ∃ j : Fin 5, j ≠ a ∧ j ≠ b ∧ rE (dIdx a j) ≠ 0 := by
      obtain ⟨n₀, hn₀⟩ := hrE
      have hex2 : ∃ n₁ : Fin 4, n₁ ≠ n₀ ∧ rE n₁ ≠ 0 := by
        by_contra hall; push Not at hall
        have hsum0 : ∑ n : Fin 4, rE n = rE n₀ := by
          rw [Finset.sum_eq_single n₀]
          · intro n _ hnn; exact hall n hnn
          · intro h; exact absurd (Finset.mem_univ n₀) h
        rw [hrE_sum] at hsum0; exact hn₀ hsum0.symm
      obtain ⟨n₁, hn10, hn₁⟩ := hex2
      by_cases hb0 : a.succAbove n₀ = b
      · refine ⟨a.succAbove n₁, Fin.succAbove_ne a n₁, ?_, by rwa [dIdx_succAbove]⟩
        intro h1; exact hn10 (Fin.succAbove_right_injective (h1.trans hb0.symm))
      · exact ⟨a.succAbove n₀, Fin.succAbove_ne a n₀, hb0, by rwa [dIdx_succAbove]⟩
    have hj_mem : j ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hja, Finset.mem_univ j⟩
    have heq := congrArg (fun p : DevPoly K ↦ p.coeff (Finsupp.single (missPair a b hab) 1))
      (hkfun a j hj_mem)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul,
      coeff_cForm_of_val_false P a j (missPair_val_left hab),
      coeff_aForm_of_val_true P j (missPair_val_of_ne hab hja hjb),
      zero_add, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left hrj
  have hk_kill : ∀ (i j : Fin 5) (hj : j ∈ Finset.univ.erase i),
      kfun i j hj * rE (dIdx j i) = 0 := by
    intro i j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have heq := congrArg (fun p : DevPoly K ↦ p.coeff (Finsupp.single (missPair i j hji.symm) 1))
      (hkfun i j hj)
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul,
      coeff_cForm_of_val_false P i j (missPair_val_left hji.symm),
      hF1_triple i j hji.symm, mul_zero, add_zero,
      missPair_symm hji.symm, coeff_aForm_missPair P hji] at heq
    exact heq.symm
  -- Final contradiction: `eta = 0`!
  have heta0 : eta = 0 := by
    by_cases hr0 : rE 0 ≠ 0
    · rw [← hsum_k 0]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      simp only [hj, dite_true]
      have hji : j ≠ 0 := (Finset.mem_erase.mp hj).1
      have hd : dIdx j 0 = 0 := by fin_cases j <;> first | exact absurd rfl hji | rfl
      have hk0 := hk_kill 0 j hj
      rw [hd] at hk0
      exact (mul_eq_zero.mp hk0).resolve_right hr0
    · push Not at hr0
      by_cases hr3 : rE 3 ≠ 0
      · rw [← hsum_k 4]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [hj, dite_true]
        have hji : j ≠ 4 := (Finset.mem_erase.mp hj).1
        have hd : dIdx j 4 = 3 := by fin_cases j <;> first | exact absurd rfl hji | rfl
        have hk0 := hk_kill 4 j hj
        rw [hd] at hk0
        exact (mul_eq_zero.mp hk0).resolve_right hr3
      · push Not at hr3
        have hr12 : rE 1 + rE 2 = 0 := by
          have := hrE_sum; simp only [Fin.sum_univ_four, hr0, hr3] at this; linear_combination this
        have hr1 : rE 1 ≠ 0 := by
          intro h1
          have h2 : rE 2 = 0 := by linear_combination hr12 - h1
          obtain ⟨n, hn⟩ := hrE
          fin_cases n
          · exact hn hr0
          · exact hn h1
          · exact hn h2
          · exact hn hr3
        have hr2 : rE 2 ≠ 0 := fun h2 ↦ hr1 (by linear_combination hr12 - h2)
        rw [← hsum_k 2]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [hj, dite_true]
        have hji : j ≠ 2 := (Finset.mem_erase.mp hj).1
        have hk0 := hk_kill 2 j hj
        fin_cases j
        · exact (mul_eq_zero.mp (by simpa [dIdx] using hk0)).resolve_right hr1
        · exact (mul_eq_zero.mp (by simpa [dIdx] using hk0)).resolve_right hr1
        · exact absurd rfl hji
        · exact (mul_eq_zero.mp (by simpa [dIdx] using hk0)).resolve_right hr2
        · exact (mul_eq_zero.mp (by simpa [dIdx] using hk0)).resolve_right hr2
  exact heta_ne heta0

end MainZ1

end IntegrableSystems.BHCC.Quadric
