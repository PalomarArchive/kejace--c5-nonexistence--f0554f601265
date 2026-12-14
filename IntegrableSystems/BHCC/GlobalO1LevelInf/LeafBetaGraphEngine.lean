module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaSweepMod
public import IntegrableSystems.BHCC.GlobalO1LevelInf.CompensationEngine

/-!
# The graph device, both branches, on a collapse (`LeafBetaGraphEngine`, O1 lane BETA)

Let `φ` be a collapse of the `Q₅` data and `q` an irreducible polynomial in the data, of degree one
in some variable, that divides both cleared polynomials of lower `j₀` on `φ`. Module `LeafBetaGraph`
gives two alternatives: `q` divides the two-point Wronskian of upper `i`, or `q` divides both
cleared polynomials of upper `j₀`. This module resolves each alternative by a triangular sweep.

* `eq_zero_of_dvd_of_indep`: a multiple of `q` that does not depend on a variable of `q` is zero.
* `eq_zero_of_sweepSpec_eq_zero`: a test polynomial that vanishes at every profile of an upper face
  with injective direct coordinates is zero.
* `dvd_prod_or_dvd_upper_of_graph` (**first alternative**): if the three lowers `≠ i, j₀` are swept
  by vertices that are not in `q` and `q` contains a variable that is not a direct coordinate of
  upper `i`, then `q` divides the product of the three slopes and the three slot Wronskians, or `q`
  divides both cleared polynomials of upper `j₀`.
* `false_of_dvd_upper_of_graph` (**second alternative**): the cleared pair of upper `j₀` has no
  irreducible common factor `q` of degree one in a vertex `Y` that enters upper `j₀` only through
  the top of lower `i`, unless `q` divides the slope of lower `i` or a swept slot is dead. The proof
  moves `Y` to the root of `q`: this changes only the slot of `Z_i`, so `W_{slot}(P)` vanishes at the
  profile of upper `j₀` for generic data, and the ordinary sweep `eval_zero_of_sweepN` applies.

No statement assumes Stratum 5c.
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

section LeafBetaGraphEngine

variable {K : Type*} [Field K]

/-- A multiple of `q` that does not depend on a variable `w` of `q` is zero. -/
theorem eq_zero_of_dvd_of_indep [Infinite K] {σ : Type*} [DecidableEq σ]
    {q G : MvPolynomial σ K} {w : σ} (hw : w ∈ q.vars) (hdvd : q ∣ G)
    (hind : ∀ (a : σ → K) (t : K), eval (update a w t) G = eval a G) : G = 0 := by
  classical
  by_contra hG
  have hGz : G = evalZeroVar w G := by
    refine MvPolynomial.funext fun a ↦ ?_
    rw [eval_evalZeroVar, hind]
  have hnot : w ∉ G.vars := by rw [hGz]; exact notMem_vars_evalZeroVar w G
  obtain ⟨R, hR⟩ := hdvd
  have hq0 : q ≠ 0 := left_ne_zero_of_mul (hR ▸ hG)
  have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hG)
  have hdeg := degreeOf_mul_eq hq0 hR0 (n := w)
  rw [← hR] at hdeg
  have h1 : G.degreeOf w = 0 := by rwa [mem_vars_iff_degreeOf_ne_zero, not_not] at hnot
  have h2 : q.degreeOf w ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hw
  omega

/-- `sweepSpec φ r z F` does not depend on a vertex that is not a direct coordinate of upper `r`. -/
theorem eval_update_sweepSpec_of_not_up (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5)
    (z : Fin 5 → K) (F : MvPolynomial NonTop4 K) (w : InitialVertex 4)
    (hw : ∀ (u : NonTop4) (hlt : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hlt⟩ ≠ w) (a : InitialData 4 K) (t : K) :
    eval (update a w t) (sweepSpec φ r z F) = eval a (sweepSpec φ r z F) := by
  rw [eval_sweepSpec, eval_sweepSpec, sweepProf_update_data_of_not_up φ a r z w t hw]

/-- A polynomial on a lower face does not depend on a vertex outside the image of that lower. -/
theorem eval_update_rename_lower_of_not_mem (φ : InitialVertex 4 → InitialVertex 4) (m : Fin 5)
    (F : MvPolynomial NonTop4 K) (e : InitialVertex 4)
    (he : ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e) (a : InitialData 4 K) (t : K) :
    eval (update a e t) (rename (φ ∘ lowerInitSub m) F) = eval a (rename (φ ∘ lowerInitSub m) F) := by
  rw [eval_rename, eval_rename]
  refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
  exact update_of_ne (he u) _ _

/-- If `F` vanishes at every profile of upper `r` (direct coordinates injective, arbitrary constants
at the solved slots), then `F = 0`. -/
theorem eq_zero_of_sweepSpec_eq_zero [Infinite K] (φ : InitialVertex 4 → InitialVertex 4)
    (r : Fin 5) (F : MvPolynomial NonTop4 K)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (h0 : ∀ z : Fin 5 → K, sweepSpec φ r z F = 0) : F = 0 := by
  classical
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  let S := {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4}
  let emb : S → InitialVertex 4 := fun u ↦ φ ⟨Fin.insertNth r true u.1.1, u.2⟩
  let a : InitialData 4 K := fun w ↦ if hex : ∃ u : S, emb u = w then g hex.choose.1 else 0
  have hga : sweepProf φ a r (fun m ↦ g (upSlot r m)) = g := by
    funext u; unfold sweepProf; split_ifs with hw
    · have hex : ∃ u' : S, emb u' = emb ⟨u, hw⟩ := ⟨⟨u, hw⟩, rfl⟩
      change a (emb ⟨u, hw⟩) = g u
      simp only [a, hex, dite_true]
      exact congrArg (fun u' : S ↦ g u'.1) (hφ_inj hex.choose_spec)
    · exact congrArg g (eq_upSlot_of_not_lt r u hw).1.symm
  rw [← hga, ← eval_sweepSpec, h0, map_zero]

/-- **Graph device, first alternative resolved.** Let `q` be irreducible, of degree one in some
variable, and divide both cleared polynomials of lower `j₀` on the collapse `φ`. Let the three
lowers `k j ≠ i, j₀` be swept triangularly by vertices `v j` that are hidden from upper `i` and do
not occur in `q`, and let `q` contain a variable `w₁` that is not a direct coordinate of upper `i`.
Then `q` divides the product of the three slopes and the three slot Wronskians, or `q` divides both
cleared polynomials of upper `j₀`. -/
theorem dvd_prod_or_dvd_upper_of_graph [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ i)
    (hcover : ∀ m : Fin 5, m ≠ i → m ≠ j₀ → ∃ j, k j = m)
    (v : Fin 3 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
      φ ⟨Fin.insertNth i true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ j j' : Fin 3, j < j' → ∀ u : NonTop4, φ (lowerInitSub (k j) u) ≠ v j')
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth i true u.1) < 4} ↦
      φ ⟨Fin.insertNth i true u.1.1, u.2⟩))
    {q : MvPolynomial (InitialVertex 4) K} {w₀ : InitialVertex 4}
    (hq : Irreducible q) (hqdeg : q.degreeOf w₀ = 1) (hvq : ∀ j, v j ∉ q.vars)
    (hA : q ∣ rename φ (lowerA4 (polyFn P) j₀)) (hB : q ∣ rename φ (lowerB4 (polyFn P) j₀))
    {w₁ : InitialVertex 4} (hw₁ : w₁ ∈ q.vars)
    (hw₁_up : ∀ (u : NonTop4) (hlt : Cube.weight (Fin.insertNth i true u.1) < 4),
      φ ⟨Fin.insertNth i true u.1, hlt⟩ ≠ w₁) :
    q ∣ (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j))) ∨
      (q ∣ rename φ (upperA4 (polyFn P) j₀) ∧ q ∣ rename φ (upperB4 (polyFn P) j₀)) := by
  rcases dvd_rename_upperTwoPoint4_or_dvd_upper h φ hq hqdeg hij hA hB 0 1 with hD | hII
  · by_cases hprod : q ∣ (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)))
    · exact Or.inl hprod
    · exfalso
      have hspec : ∀ z : Fin 5 → K, sweepSpec φ i z (wronskianSub P (upSlot i j₀)) = 0 := fun z ↦
        eq_zero_of_dvd_of_indep hw₁
          ((dvd_or_dvd_sweepSpec_wronskian_of_dvd_twoPoint h φ hij k hk_inj hk_ne hcover v
            hv_not_up hv_tri s hv_slot hq hqdeg hvq hD z).resolve_left hprod)
          (eval_update_sweepSpec_of_not_up φ i z _ w₁ hw₁_up)
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (eq_zero_of_sweepSpec_eq_zero φ i _ hφ_inj hspec)
  · exact Or.inr hII

/-- **Graph device, second alternative excluded.** Let `Y` be a vertex that enters upper `j₀` only
through the top of lower `i` (it is not a direct coordinate of upper `j₀`, it is in none of the
three other lowers, and it is the slot `sY` of lower `i`). The cleared pair of upper `j₀` on the
collapse `φ` has no irreducible common factor `q` of degree one in `Y`, unless `q` divides the slope
of lower `i`, or one of the three swept lowers has zero slope or a dead swept slot on `φ`. -/
theorem false_of_dvd_upper_of_graph [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ j₀)
    (hcover : ∀ m : Fin 5, m ≠ j₀ → m ≠ i → ∃ j, k j = m)
    (v : Fin 3 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth j₀ true u.1) < 4),
      φ ⟨Fin.insertNth j₀ true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ j j' : Fin 3, j < j' → ∀ u : NonTop4, φ (lowerInitSub (k j) u) ≠ v j')
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth j₀ true u.1) < 4} ↦
      φ ⟨Fin.insertNth j₀ true u.1.1, u.2⟩))
    (Y : InitialVertex 4) (sY : NonTop4)
    (hY_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth j₀ true u.1) < 4),
      φ ⟨Fin.insertNth j₀ true u.1, hw⟩ ≠ Y)
    (hY_low : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) ≠ Y)
    (hY_slot : ∀ u : NonTop4, φ (lowerInitSub i u) = Y ↔ u = sY)
    {q : MvPolynomial (InitialVertex 4) K} (hq : Irreducible q) (hqdeg : q.degreeOf Y = 1)
    (hUA : q ∣ rename φ (upperA4 (polyFn P) j₀)) (hUB : q ∣ rename φ (upperB4 (polyFn P) j₀))
    (hqA : ¬ q ∣ rename φ (lowerA4 (polyFn P) i))
    (hAk : ∀ j, rename φ (lowerA4 (polyFn P) (k j)) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0) : False := by
  classical
  have hMA := h.multiAffine
  set σ : NonTop4 := upSlot j₀ i with hσ
  have hji : i ≠ j₀ := fun hEq ↦ hij hEq.symm
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  -- `q` along the `Y`-line
  set q1 : MvPolynomial (InitialVertex 4) K := pderiv Y q with hq1
  set q0 : MvPolynomial (InitialVertex 4) K := evalZeroVar Y q with hq0
  have hqle : q.degreeOf Y ≤ 1 := le_of_eq hqdeg
  have hq_lin (a : InitialData 4 K) (t : K) :
      eval (update a Y t) q = t * eval a q1 + eval a q0 := by
    rw [eval_update_of_degreeOf_le_one hqle a t, hq0, eval_evalZeroVar]
  have hYq : Y ∈ q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, hqdeg]; exact one_ne_zero
  have hq1_ne : q1 ≠ 0 := by
    intro h0
    have hsplit := eq_X_mul_pderiv_add_evalZeroVar hqle
    rw [← hq1, h0, mul_zero, zero_add] at hsplit
    exact (by rw [hsplit]; exact notMem_vars_evalZeroVar Y q : Y ∉ q.vars) hYq
  have hq1_indep (a : InitialData 4 K) (t : K) : eval (update a Y t) q1 = eval a q1 :=
    eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hqle) a t
  -- the slope of lower `i` along the `Y`-line
  set α1 : MvPolynomial (InitialVertex 4) K :=
    rename (φ ∘ lowerInitSub i) (pderiv sY (topASub P)) with hα1
  set α0 : MvPolynomial (InitialVertex 4) K :=
    rename (φ ∘ lowerInitSub i) (evalZeroVar sY (topASub P)) with hα0
  have hA_lin (a : InitialData 4 K) (t : K) :
      eval (update a Y t ∘ φ) (lowerA4 (polyFn P) i) = t * eval a α1 + eval a α0 := by
    have hcomp : (update a Y t ∘ φ) ∘ lowerInitSub i = update (a ∘ φ ∘ lowerInitSub i) sY t :=
      update_comp_of_iff (c := φ ∘ lowerInitSub i) hY_slot a t
    rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp,
      eval_update_of_degreeOf_le_one (hAdeg sY), hα1, hα0, eval_rename, eval_rename,
      eval_evalZeroVar]
  set R : MvPolynomial (InitialVertex 4) K := q1 * α0 - q0 * α1 with hR
  have hR_ne : R ≠ 0 := by
    intro h0
    apply hqA
    have hdvd : q ∣ q1 * rename φ (lowerA4 (polyFn P) i) := by
      refine dvd_of_irred_degreeOf_eq_one_of_eval_zero hq hqdeg fun a haq ↦ ?_
      have h1 := hq_lin a (a Y)
      rw [update_eq_self, haq] at h1
      have h2 := hA_lin a (a Y)
      rw [update_eq_self] at h2
      have h3 := congrArg (MvPolynomial.eval a) h0
      rw [hR, map_sub, map_mul, map_mul, map_zero] at h3
      rw [map_mul, eval_rename, h2]
      linear_combination eval a α1 * h1.symm + h3
    have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
    refine (hprime.dvd_or_dvd hdvd).resolve_left fun hq1dvd ↦ hq1_ne ?_
    exact eq_zero_of_dvd_of_indep hYq hq1dvd hq1_indep
  -- base point
  have hprodne : q1 * R * (∏ j : Fin 3, rename φ (lowerA4 (polyFn P) (k j))) *
      ∏ j : Fin 3, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hq1_ne hR_ne)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hAk j)) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprodne
  rw [map_mul, map_mul, map_prod, map_prod] at ha₀
  have ha₀G : eval a₀ (q1 * R) ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1
  have ha₀low (j : Fin 3) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2) j
      (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hnc (j : Fin 3) := exists_nc_of_wronskian_at_slot hMA φ (k j) (v j) (s j) (hv_slot j) a₀
    (by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
      rwa [eval_rename] at h1)
  have hF_indep : ∀ m : Fin 5, m ≠ j₀ → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot j₀ m) c) (wronskianSub P σ) = eval g (wronskianSub P σ) := by
    intro m hmj hmk g c
    have hm : m = i := by
      by_contra hne
      obtain ⟨j, hj⟩ := hcover m hmj hne
      exact hmk j hj
    subst hm
    exact eval_update_wronskianSub_self hMA σ g c
  have hvan : ∀ a : InitialData 4 K, eval a (q1 * R) ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a j₀) (wronskianSub P σ) = 0 := by
    intro a hG hlow
    rw [map_mul] at hG
    have hq1a : eval a q1 ≠ 0 := (mul_ne_zero_iff.mp hG).1
    have hRa : eval a R ≠ 0 := (mul_ne_zero_iff.mp hG).2
    set t₀ : K := -eval a q0 / eval a q1 with ht₀
    set a' : InitialData 4 K := update a Y t₀ with ha'
    have hq' : eval a' q = 0 := by
      rw [ha', hq_lin, ht₀]; field_simp; ring
    have hUA' : eval (a' ∘ φ) (upperA4 (polyFn P) j₀) = 0 := by
      obtain ⟨S, hS⟩ := hUA
      rw [← eval_rename, hS, map_mul, hq', zero_mul]
    have hUB' : eval (a' ∘ φ) (upperB4 (polyFn P) j₀) = 0 := by
      obtain ⟨S, hS⟩ := hUB
      rw [← eval_rename, hS, map_mul, hq', zero_mul]
    have hlow_k (j : Fin 3) : eval (a' ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0 := by
      have heq : eval (a' ∘ φ) (lowerA4 (polyFn P) (k j)) =
          eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
        refine congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) (funext fun u ↦ ?_)
        exact update_of_ne (hY_low j u) _ _
      rw [heq]; exact hlow j
    have hlow_i : eval (a' ∘ φ) (lowerA4 (polyFn P) i) ≠ 0 := by
      rw [ha', hA_lin, ht₀]
      have hval : -eval a q0 / eval a q1 * eval a α1 + eval a α0 = eval a R / eval a q1 := by
        rw [hR, map_sub, map_mul, map_mul]; field_simp; ring
      rw [hval]; exact div_ne_zero hRa hq1a
    have hslopes : ∀ m : Fin 5, m ≠ j₀ → eval (a' ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m hm
      by_cases hmi : m = i
      · subst hmi; exact hlow_i
      · obtain ⟨j, hj⟩ := hcover m hm hmi
        rw [← hj]; exact hlow_k j
    have hprodne' : (∏ m ∈ Finset.univ.erase j₀, eval (a' ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ hslopes m (Finset.mem_erase.mp hm).1
    have hAev := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ φ) j₀ hslopes
    have hBev := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ φ) j₀ hslopes
    dsimp only at hAev hBev
    rw [hUA'] at hAev
    rw [hUB'] at hBev
    have hA0 : eval (collapseUpperProf P φ a' j₀) (topASub P) = 0 :=
      (mul_eq_zero.mp hAev.symm).resolve_left hprodne'
    have hB0 : eval (collapseUpperProf P φ a' j₀) (topBSub P) = 0 :=
      (mul_eq_zero.mp hBev.symm).resolve_left hprodne'
    have hW0 : eval (collapseUpperProf P φ a' j₀) (wronskianSub P σ) = 0 := by
      rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0, mul_zero, zero_mul, sub_zero]
    -- the two profiles differ only in the slot `σ`
    have hZ : lowerZ P φ a' =
        update (update (lowerZ P φ a) j₀ (lowerZ P φ a' j₀)) i (lowerZ P φ a' i) := by
      funext m
      by_cases hm : m = i
      · subst hm; rw [update_self]
      · rw [update_of_ne hm]
        by_cases hmj : m = j₀
        · subst hmj; rw [update_self]
        · rw [update_of_ne hmj]
          obtain ⟨j, rfl⟩ := hcover m hmj hm
          exact lowerZ_update_of_not_mem hMA φ a (k j) Y t₀ (hY_low j)
    have hprof : collapseUpperProf P φ a' j₀ =
        update (collapseUpperProf P φ a j₀) σ (lowerZ P φ a' i) := by
      rw [collapseUpperProf_eq_sweepProf, hZ, ha',
        sweepProf_update_data_of_not_up φ a j₀ _ Y t₀ hY_up, sweepProf_update φ a j₀ _ hji,
        sweepProf_update_self, collapseUpperProf_eq_sweepProf, update_self]
    rw [hprof, eval_update_wronskianSub_self hMA σ] at hW0
    exact hW0
  have hzero := eval_zero_of_sweepN hMA φ j₀ k hk_inj hk_ne v hφ_inj hv_not_up hv_tri (q1 * R) a₀
    ha₀G ha₀low hnc (wronskianSub P σ) hF_indep hvan
  exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA σ hzero

end LeafBetaGraphEngine

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
