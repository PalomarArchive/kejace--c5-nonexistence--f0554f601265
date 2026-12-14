module

public import IntegrableSystems.BHCC.Quadric.ZeroLayerBase
public import IntegrableSystems.BHCC.Quadric.ZeroLayerDivisor
public import IntegrableSystems.BHCC.Quadric.ZeroLayerPole
public import IntegrableSystems.BHCC.Quadric.ZeroLayerFullTriple

/-!
# Z2 (Part 2): Final zero-layer exclusion (`layerPoly P ≠ 0`)

Formalization of `docs/conjectures/o1-zero-layer-final-exclusion.md`:
over a characteristic-zero field `K`, an irreducible, full-support, consistent multiaffine
quadric `P` cannot have `layerPoly P = 0`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section SecondDivisor

variable {K : Type*} [Field K]

/-- Eliminating a variable via a degree-≤1 polynomial preserves `totalDegree ≤ 1`. -/
private theorem totalDegree_elimVarHom_le {σ : Type*} [DecidableEq σ] (y : σ) (c : K)
    {r : MvPolynomial {w // w ≠ y} K} (hr : r.totalDegree ≤ 1)
    {f : MvPolynomial σ K} (hf : f.totalDegree ≤ 1) :
    (elimVarHom y c r f).totalDegree ≤ 1 := by
  classical
  rw [f.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  have hsum_le : d.sum (fun _ e ↦ e) ≤ 1 := (le_totalDegree hd).trans hf
  rw [MvPolynomial.monomial_eq, map_mul, elimVarHom_C, map_finsuppProd]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hsum_le
  dsimp only
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  by_cases hwy : w = y
  · subst hwy
    rw [elimVarHom_X_self]
    have hle : (-C c⁻¹ * r).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp [totalDegree_neg, totalDegree_C, hr])
    exact (Nat.mul_le_mul_left _ hle).trans (by rw [mul_one])
  · rw [elimVarHom_X_ne _ _ _ hwy, totalDegree_X, mul_one]

/-- `elimVarHom` has a right inverse `rename Subtype.val`, hence is surjective. -/
private theorem elimVarHom_rename_subtype {σ : Type*} [DecidableEq σ] (y : σ) (c : K)
    (r : MvPolynomial {w // w ≠ y} K) (g : MvPolynomial {w // w ≠ y} K) :
    elimVarHom y c r (MvPolynomial.rename Subtype.val g) = g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [elimVarHom_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p w ih =>
    rw [map_mul, rename_X, map_mul, ih, elimVarHom_X_ne _ _ _ w.2]

/-- If `y ∉ f.vars`, then `rename Subtype.val (elimVarHom y c r f) = f`. -/
private theorem rename_subtype_elimVarHom_of_notMem_vars {σ : Type*} [DecidableEq σ] (y : σ)
    (c : K) (r : MvPolynomial {w // w ≠ y} K) {f : MvPolynomial σ K} (hy : y ∉ f.vars) :
    MvPolynomial.rename Subtype.val (elimVarHom y c r f) = f := by
  have hcomp : (MvPolynomial.rename Subtype.val).toRingHom.comp (elimVarHom y c r) =
      (MvPolynomial.aeval (fun w : σ ↦
        if w = y then MvPolynomial.rename Subtype.val (-C c⁻¹ * r) else MvPolynomial.X w)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [elimVarHom_C]
    · intro w
      by_cases hwy : w = y
      · subst hwy; simp [elimVarHom_X_self]
      · simp [elimVarHom_X_ne _ _ _ hwy, hwy]
  change ((MvPolynomial.rename Subtype.val).toRingHom.comp (elimVarHom y c r)) f = f
  rw [hcomp]
  change MvPolynomial.aeval _ f = AlgHom.id K (MvPolynomial σ K) f
  refine algHom_congr_of_vars fun w hw ↦ ?_
  have hwy : w ≠ y := fun h ↦ hy (h ▸ hw)
  simp [hwy]

/-- Divisibility modulo `L` via `elimVarHom` is independent of which variable `y` was eliminated:
`φk f ∣ φk g ↔ ∃ Q, L ∣ g - Q * f`. -/
private theorem elimVarHom_dvd_iff {σ : Type*} [DecidableEq σ] {L : MvPolynomial σ K}
    (hL : L.totalDegree ≤ 1) {y : σ} (hcy : L.coeff (Finsupp.single y 1) ≠ 0)
    (f g : MvPolynomial σ K) :
    elimVarHom y (L.coeff (Finsupp.single y 1)) (restPoly L y) f ∣
      elimVarHom y (L.coeff (Finsupp.single y 1)) (restPoly L y) g ↔
    ∃ Q : MvPolynomial σ K, L ∣ g - Q * f := by
  let φ := elimVarHom y (L.coeff (Finsupp.single y 1)) (restPoly L y)
  have hzero := elimVarHom_eq_zero_iff hL hcy
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨MvPolynomial.rename Subtype.val q, (hzero _).mp ?_⟩
    rw [map_sub, map_mul, elimVarHom_rename_subtype, hq, mul_comm, sub_self]
  · rintro ⟨Q, hQ⟩
    refine ⟨φ Q, ?_⟩
    have h1 := (hzero _).mpr hQ
    rw [map_sub, map_mul] at h1
    linear_combination h1

private theorem notMem_vars_lowerA4_of_val_true [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0) {j : Fin 5} {y' : InitialVertex 4}
    (hy' : y'.1 j = true) : y' ∉ (lowerA4 (polyFn P) j).vars := by
  intro hmem
  rw [lowerA4_eq_sum_of_layerA_zero hQ hA j] at hmem
  have hsub := vars_sum_subset _ _ hmem
  obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hsub
  split_ifs at hv with hvt
  · simp at hv
  · have hsub2 := vars_mul _ _ hv
    rw [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at hsub2
    have h1 := congrArg (fun u : InitialVertex 4 ↦ u.1 j) hsub2
    rw [lowerInit_val_self, hy'] at h1; exact Bool.false_ne_true h1.symm

private theorem notMem_vars_lowerB4_of_val_true [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {j : Fin 5} {y' : InitialVertex 4}
    (hy' : y'.1 j = true) : y' ∉ (lowerB4 (polyFn P) j).vars := by
  intro hmem
  rw [lowerB4_eq_aeval hQ j] at hmem
  have hsub := vars_aeval_subset'' _ (topFree P) hmem
  obtain ⟨v, hv_free, hv⟩ := Finset.mem_biUnion.mp hsub
  have hvt : v ≠ top4V := fun h0 ↦ top4V_notMem_vars_topFree P (h0 ▸ hv_free)
  have hlv : lowerVec4 0 j v = (X (lowerInit j v hvt) : MvPolynomial (InitialVertex 4) K) := by
    simp [lowerVec4, lower4_of_ne_top j hvt, lowerInit]
  rw [hlv, vars_X, Finset.mem_singleton] at hv
  have h1 := congrArg (fun u : InitialVertex 4 ↦ u.1 j) hv
  rw [lowerInit_val_self, hy'] at h1; exact Bool.false_ne_true h1.symm

private theorem not_dvd_elimVarHom_lowerB4_of_notMem [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0)
    {k j : Fin 5} {y y' : InitialVertex 4}
    (hcy : (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0)
    (hcy' : (lowerA4 (polyFn P) k).coeff (Finsupp.single y' 1) ≠ 0)
    (hy'_not_Lj : y' ∉ (lowerA4 (polyFn P) j).vars)
    (hy'_not_Mj : y' ∉ (lowerB4 (polyFn P) j).vars) :
    ¬ elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y) (lowerA4 (polyFn P) j) ∣
      elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y) (lowerB4 (polyFn P) j) := by
  intro hdvd0
  have hLk_deg := totalDegree_lowerA4_le h.isQuadric k
  have hQ_dvd := (elimVarHom_dvd_iff hLk_deg hcy _ _).mp hdvd0
  obtain ⟨q, hq⟩ := (elimVarHom_dvd_iff hLk_deg hcy' _ _).mpr hQ_dvd
  have hdvd : lowerA4 (polyFn P) j ∣ lowerB4 (polyFn P) j := by
    refine ⟨MvPolynomial.rename Subtype.val q, ?_⟩
    have h1 := congrArg (MvPolynomial.rename Subtype.val) hq
    rw [map_mul, rename_subtype_elimVarHom_of_notMem_vars _ _ _ hy'_not_Mj,
      rename_subtype_elimVarHom_of_notMem_vars _ _ _ hy'_not_Lj] at h1
    exact h1
  exact not_dvd_lowerB4_of_irreducible h hA j hdvd

/-- **Second-divisor nondivisibility (`§3`)**: when `rCoeff P` has at least two nonzero entries,
for any `k` and `j ≠ k` and any `y` eliminated from `L_k`, `φk (L_j)` does not divide `φk (M_j)`. -/
private theorem not_dvd_elimVarHom_lowerB4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0)
    (hr2 : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ rCoeff P n₁ ≠ 0 ∧ rCoeff P n₂ ≠ 0)
    {k j : Fin 5} (hjk : j ≠ k)
    {y : InitialVertex 4} (hcy : (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0) :
    ¬ elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y) (lowerA4 (polyFn P) j) ∣
      elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y) (lowerB4 (polyFn P) j) := by
  have hQ := h.isQuadric
  obtain ⟨n₁, n₂, hn12, hr1, hr2'⟩ := hr2
  obtain ⟨p, hpk, hpj, hrp⟩ : ∃ p : Fin 5, p ≠ k ∧ p ≠ j ∧ rCoeff P (dIdx k p) ≠ 0 := by
    by_cases hj1 : k.succAbove n₁ = j
    · refine ⟨k.succAbove n₂, Fin.succAbove_ne k n₂, ?_, by rwa [dIdx_succAbove]⟩
      intro h2; exact hn12 (Fin.succAbove_right_injective (hj1.trans h2.symm))
    · exact ⟨k.succAbove n₁, Fin.succAbove_ne k n₁, hj1, by rwa [dIdx_succAbove]⟩
  have hcy' : (lowerA4 (polyFn P) k).coeff (Finsupp.single (missPair p k hpk) 1) ≠ 0 := by
    rw [coeff_lowerA4_missPair hQ hpk]; exact hrp
  have hy'_true : (missPair p k hpk).1 j = true := missPair_val_of_ne hpk (Ne.symm hpj) hjk
  exact not_dvd_elimVarHom_lowerB4_of_notMem h hA hcy hcy'
    (notMem_vars_lowerA4_of_val_true hQ hA hy'_true)
    (notMem_vars_lowerB4_of_val_true hQ hy'_true)

/-- Exact formulas for `φk (upperA4 i)` and `φk (upperB4 i)` for `i ≠ k` under `elimVarHom` on `L_k`. -/
private theorem elimVarHom_upper_of_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    {k i : Fin 5} (hik : i ≠ k) {y : InitialVertex 4}
    (hcy : (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0) :
    let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y)
    φk (upperA4 (polyFn P) i) =
      -(C (rCoeff P (dIdx i k)) * φk (lowerB4 (polyFn P) k) *
        ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) ∧
    φk (upperB4 (polyFn P) i) =
      φk (lowerB4 (polyFn P) k) *
        (-(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) +
          ∑ j ∈ (Finset.univ.erase i).erase k,
            C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
              ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l)) := by
  intro φk
  have hLk_zero : φk (lowerA4 (polyFn P) k) = 0 :=
    (elimVarHom_eq_zero_iff (totalDegree_lowerA4_le hQ k) hcy _).mpr dvd_rfl
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
  have hprod_i : ∏ l ∈ Finset.univ.erase i, φk (lowerA4 (polyFn P) l) = 0 :=
    Finset.prod_eq_zero hk_mem hLk_zero
  constructor
  · rw [upperA4_eq_quadric hQ hLne i, map_sub, map_mul, map_prod, hprod_i, mul_zero, zero_sub, map_sum]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp only [map_mul, map_prod, φk, elimVarHom_C]
    · intro j _ hjk
      simp only [map_mul, map_prod]
      have hk2 : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hk_mem⟩
      rw [Finset.prod_eq_zero hk2 hLk_zero, mul_zero]
    · intro hk'; exact absurd hk_mem hk'
  · rw [upperB4_eq_quadric hQ hLne i, map_add, map_sub, map_mul, map_prod, hprod_i, mul_zero, zero_sub,
      map_sum, map_sum]
    have hsingle : (∑ j ∈ Finset.univ.erase i,
        φk (upperC P i j * lowerB4 (polyFn P) j * ∏ l ∈ (Finset.univ.erase i).erase j, lowerA4 (polyFn P) l)) =
        φk (lowerB4 (polyFn P) k) * (φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) := by
      rw [Finset.sum_eq_single k]
      · simp only [map_mul, map_prod]; ring
      · intro j _ hjk
        simp only [map_mul, map_prod]
        have hk2 : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨Ne.symm hjk, hk_mem⟩
        rw [Finset.prod_eq_zero hk2 hLk_zero, mul_zero]
      · intro hk'; exact absurd hk_mem hk'
    have hdouble : (∑ j ∈ Finset.univ.erase i,
        φk (∑ m ∈ Finset.univ.erase i,
          if j < m then
            C (sCoeff P (dIdx i j) (dIdx i m)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) m *
              ∏ l ∈ ((Finset.univ.erase i).erase j).erase m, lowerA4 (polyFn P) l
          else 0)) =
        φk (lowerB4 (polyFn P) k) *
          ∑ j ∈ (Finset.univ.erase i).erase k,
            C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
              ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := by
      have hinner : ∀ j ∈ Finset.univ.erase i,
          φk (∑ m ∈ Finset.univ.erase i,
            if j < m then
              C (sCoeff P (dIdx i j) (dIdx i m)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) m *
                ∏ l ∈ ((Finset.univ.erase i).erase j).erase m, lowerA4 (polyFn P) l
            else 0) =
          if j = k then
            φk (lowerB4 (polyFn P) k) *
              ∑ m ∈ (Finset.univ.erase i).erase k,
                if k < m then
                  C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
                    ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l)
                else 0
          else if j < k then
            φk (lowerB4 (polyFn P) k) *
              (C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
                ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l))
          else 0 := by
        intro j _
        rw [map_sum]
        by_cases hjk : j = k
        · subst j
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.mul_sum,
            ← Finset.add_sum_erase _ _ hk_mem,
            ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k), map_zero, zero_add]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs
          · simp only [map_mul, map_prod, φk, elimVarHom_C]; ring
          · simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk, Finset.sum_eq_single k]
          · by_cases hlt : j < k
            · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
              simp only [map_mul, map_prod, φk, elimVarHom_C]
              rw [sCoeff_symm P (dIdx i j) (dIdx i k), Finset.erase_right_comm]; ring
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, map_zero]
          · intro m _ hmk
            split_ifs
            · simp only [map_mul, map_prod]
              have hk3 : k ∈ ((Finset.univ.erase i).erase j).erase m :=
                Finset.mem_erase.mpr ⟨Ne.symm hmk, Finset.mem_erase.mpr ⟨Ne.symm hjk, hk_mem⟩⟩
              rw [Finset.prod_eq_zero hk3 hLk_zero, mul_zero]
            · simp
          · intro hk'; exact absurd hk_mem hk'
      rw [Finset.sum_congr rfl hinner, ← Finset.add_sum_erase _ _ hk_mem,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hrest : (∑ x ∈ (Finset.univ.erase i).erase k,
          if x = k then
            φk (lowerB4 (polyFn P) k) *
              ∑ m ∈ (Finset.univ.erase i).erase k,
                if k < m then
                  C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
                    ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l)
                else 0
          else if x < k then
            φk (lowerB4 (polyFn P) k) *
              (C (sCoeff P (dIdx i k) (dIdx i x)) * φk (lowerB4 (polyFn P) x) *
                ∏ l ∈ ((Finset.univ.erase i).erase k).erase x, φk (lowerA4 (polyFn P) l))
          else 0) =
          φk (lowerB4 (polyFn P) k) *
            ∑ x ∈ (Finset.univ.erase i).erase k,
              if x < k then C (sCoeff P (dIdx i k) (dIdx i x)) * φk (lowerB4 (polyFn P) x) *
                ∏ l ∈ ((Finset.univ.erase i).erase k).erase x, φk (lowerA4 (polyFn P) l)
              else 0 := by
        conv_rhs => rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hx).1]
        split_ifs <;> simp
      rw [hrest, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
      rcases lt_or_gt_of_ne hxk with hlt | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hlt)),
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h, zero_add]
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (le_of_lt hgt)), add_zero]
    rw [hsingle, hdouble]; ring

end SecondDivisor

section FinalZ2

variable {K : Type*} [Field K] [CharZero K]

private theorem zeroLayer_triple_setup {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0)
    (hr_ne : ∃ n : Fin 4, rCoeff P n ≠ 0)
    (hr2 : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ rCoeff P n₁ ≠ 0 ∧ rCoeff P n₂ ≠ 0)
    (_hL_ne : ∀ i : Fin 5, lowerA4 (polyFn P) i ≠ 0)
    (hL_prime : ∀ i : Fin 5, Prime (lowerA4 (polyFn P) i))
    (hL_not_dvd : ∀ {i j : Fin 5}, i ≠ j → ¬ lowerA4 (polyFn P) i ∣ lowerA4 (polyFn P) j)
    (k : Fin 5)
    (htr : ∀ (i j : Fin 5), i ≠ k → j ≠ k → i ≠ j →
      ∀ (a b c : K), C a * lowerA4 (polyFn P) k + C b * lowerA4 (polyFn P) i +
        C c * lowerA4 (polyFn P) j = 0 → a = 0 ∧ b = 0 ∧ c = 0) :
    ∃ (y : InitialVertex 4) (_ : (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0),
      let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y)
      φk (lowerB4 (polyFn P) k) ≠ 0 ∧
      (∀ j : Fin 5, j ≠ k → Prime (φk (lowerA4 (polyFn P) j))) ∧
      (∀ j : Fin 5, j ≠ k → ¬ φk (lowerA4 (polyFn P) j) ∣ φk (lowerB4 (polyFn P) j)) ∧
      (∀ i j : Fin 5, i ≠ k → j ≠ k → i ≠ j →
        ¬ φk (lowerA4 (polyFn P) i) ∣ φk (lowerA4 (polyFn P) j)) := by
  have hQ := h.isQuadric
  obtain ⟨n₀, hn₀⟩ := hr_ne
  obtain ⟨y, hcy⟩ : ∃ y : InitialVertex 4, (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0 :=
    ⟨missPair (k.succAbove n₀) k (Fin.succAbove_ne k n₀), by
      rw [coeff_lowerA4_missPair hQ (Fin.succAbove_ne k n₀), dIdx_succAbove]; exact hn₀⟩
  let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
    (restPoly (lowerA4 (polyFn P) k) y)
  have hzero := elimVarHom_eq_zero_iff (totalDegree_lowerA4_le hQ k) hcy
  have hrest_deg : (restPoly (lowerA4 (polyFn P) k) y).totalDegree ≤ 1 := by
    have hlin := linear_eq_C_mul_X_add_restPoly (totalDegree_lowerA4_le hQ k) y
    have hr_eq : MvPolynomial.rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y) =
        lowerA4 (polyFn P) k - C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1)) * X y := by
      linear_combination -hlin
    have hdeg1 : (MvPolynomial.rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y)).totalDegree ≤ 1 := by
      rw [hr_eq]
      exact (totalDegree_sub _ _).trans (max_le (totalDegree_lowerA4_le hQ k)
        ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])))
    have hle : (restPoly (lowerA4 (polyFn P) k) y).totalDegree ≤
        (MvPolynomial.rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y)).totalDegree := by
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      have hmem : Finsupp.mapDomain Subtype.val d ∈
          (MvPolynomial.rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y)).support := by
        rw [mem_support_iff, coeff_rename_mapDomain _ Subtype.val_injective]
        exact mem_support_iff.mp hd
      have hsum : (Finsupp.mapDomain Subtype.val d).sum (fun _ e ↦ e) = d.sum (fun _ e ↦ e) :=
        Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      rw [← hsum]
      exact Finset.le_sup (f := fun m : InitialVertex 4 →₀ ℕ ↦ m.sum fun _ e ↦ e) hmem
    exact hle.trans hdeg1
  have hφ_deg : ∀ j : Fin 5, (φk (lowerA4 (polyFn P) j)).totalDegree ≤ 1 := fun j ↦
    totalDegree_elimVarHom_le y _ hrest_deg (totalDegree_lowerA4_le hQ j)
  have hφ_prime : ∀ j : Fin 5, j ≠ k → Prime (φk (lowerA4 (polyFn P) j)) := by
    intro j hjk
    have hdeg1 : (φk (lowerA4 (polyFn P) j)).totalDegree = 1 := by
      have hle := hφ_deg j
      have hpos : 0 < (φk (lowerA4 (polyFn P) j)).totalDegree := by
        by_contra h0
        have hd0 : (φk (lowerA4 (polyFn P) j)).totalDegree = 0 := by omega
        have hC := totalDegree_eq_zero_iff_eq_C.mp hd0
        let c := (φk (lowerA4 (polyFn P) j)).coeff 0
        have hsub : φk (lowerA4 (polyFn P) j - C c) = 0 := by
          rw [map_sub, show φk (C c) = C c from elimVarHom_C _ _ _ _, hC, sub_self]
        have hdvd := (hzero _).mp hsub
        have hsub_ne : lowerA4 (polyFn P) j - C c ≠ 0 := by
          intro h'
          have h1 := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦
            p.coeff (Finsupp.single (missPair (j.succAbove n₀) j (Fin.succAbove_ne j n₀)) 1)) h'
          rw [coeff_sub, coeff_lowerA4_missPair hQ (Fin.succAbove_ne j n₀), dIdx_succAbove,
            coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
            sub_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
          exact hn₀ h1
        have hsub_deg : (lowerA4 (polyFn P) j - C c).totalDegree ≤ 1 :=
          (totalDegree_sub _ _).trans (max_le (totalDegree_lowerA4_le hQ j) (by simp [totalDegree_C]))
        obtain ⟨μ, _, hμ⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hL_prime k)
          (totalDegree_lowerA4_le hQ k) hsub_deg hsub_ne hdvd
        have hc0 : c = 0 := by
          have h0j : (lowerA4 (polyFn P) j).coeff 0 = 0 := by
            rw [lowerA4_eq_sum_of_layerA_zero hQ hA j, coeff_sum]
            exact Finset.sum_eq_zero fun v _ ↦ by
              split_ifs
              · simp
              · rw [coeff_C_mul, coeff_X,
                  ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero]
          have h0k : (lowerA4 (polyFn P) k).coeff 0 = 0 := by
            rw [lowerA4_eq_sum_of_layerA_zero hQ hA k, coeff_sum]
            exact Finset.sum_eq_zero fun v _ ↦ by
              split_ifs
              · simp
              · rw [coeff_C_mul, coeff_X,
                  ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero), mul_zero]
          have h1 := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦ p.coeff 0) hμ
          rw [coeff_sub, h0j, coeff_C, ite_eq_left_iff.mpr fun h' ↦ absurd rfl h',
            coeff_C_mul, h0k, mul_zero] at h1
          linear_combination -h1
        rw [hc0, map_zero, sub_zero] at hdvd
        exact hL_not_dvd (Ne.symm hjk) hdvd
      omega
    obtain ⟨w, hw⟩ : ∃ w : {u // u ≠ y}, (φk (lowerA4 (polyFn P) j)).coeff (Finsupp.single w 1) ≠ 0 := by
      by_contra hall; push Not at hall
      have hd0 : (φk (lowerA4 (polyFn P) j)).totalDegree = 0 := by
        refine Nat.eq_zero_of_le_zero ?_
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun d hd ↦ ?_
        have hle := (le_totalDegree hd).trans (hφ_deg j)
        rw [Finsupp.sum] at hle
        by_cases hd0' : d = 0
        · subst hd0'; simp
        · obtain ⟨w, rfl⟩ : ∃ w, d = Finsupp.single w 1 := by
            obtain ⟨w, hwm⟩ := Finsupp.support_nonempty_iff.mpr hd0'
            have hwpos : 0 < d w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
            have hwle := Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hwm
            have hweq : d w = 1 := by omega
            refine ⟨w, ?_⟩
            ext u; by_cases huw : u = w
            · subst huw; simp [hweq]
            · rw [Finsupp.single_eq_of_ne huw]
              by_contra hunz
              have hum : u ∈ d.support := Finsupp.mem_support_iff.mpr hunz
              have hpair := Finset.add_le_sum (s := d.support) (f := fun x ↦ d x)
                (fun _ _ ↦ Nat.zero_le _) hwm hum (Ne.symm huw)
              have hupos : 0 < d u := Nat.pos_of_ne_zero hunz; omega
          exact absurd (hall w) (mem_support_iff.mp hd)
      omega
    exact prime_of_totalDegree_le_one (hφ_deg j) hw
  refine ⟨y, hcy, ?_, hφ_prime, ?_, ?_⟩
  · intro h0
    exact not_dvd_lowerB4_of_irreducible h hA k ((hzero _).mp h0)
  · intro j hjk
    exact not_dvd_elimVarHom_lowerB4 h hA hr2 hjk hcy
  · intro i j hik hjk hij hdvd
    have hne_j : φk (lowerA4 (polyFn P) j) ≠ 0 := (hφ_prime j hjk).ne_zero
    obtain ⟨c, _, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hφ_prime i hik) (hφ_deg i) (hφ_deg j) hne_j hdvd
    have hsub : φk (lowerA4 (polyFn P) j - C c * lowerA4 (polyFn P) i) = 0 := by
      rw [map_sub, map_mul, show φk (C c) = C c from elimVarHom_C _ _ _ _, hc, sub_self]
    have hdvd_k := (hzero _).mp hsub
    by_cases hsub0 : lowerA4 (polyFn P) j - C c * lowerA4 (polyFn P) i = 0
    · exact hL_not_dvd hij ⟨C c, by linear_combination hsub0⟩
    · have hsub_deg : (lowerA4 (polyFn P) j - C c * lowerA4 (polyFn P) i).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (totalDegree_lowerA4_le hQ j)
          ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_lowerA4_le hQ i])))
      obtain ⟨μ, _, hμ⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hL_prime k)
        (totalDegree_lowerA4_le hQ k) hsub_deg hsub0 hdvd_k
      have hrel : C μ * lowerA4 (polyFn P) k + C c * lowerA4 (polyFn P) i +
          C (-1) * lowerA4 (polyFn P) j = 0 := by
        rw [map_neg, map_one]; linear_combination -hμ
      have ⟨_, _, h10⟩ := htr i j hik hjk hij μ c (-1) hrel
      exact neg_ne_zero.mpr one_ne_zero h10


private theorem zeroLayer_kill_triple {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P)
    (hL_prime : ∀ i : Fin 5, Prime (lowerA4 (polyFn P) i))
    (k i : Fin 5) (hik : i ≠ k)
    (hrik : rCoeff P (dIdx i k) = 0) (hrki : rCoeff P (dIdx k i) ≠ 0)
    (y : InitialVertex 4) (hcy : (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0) :
    let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y)
    (∀ j : Fin 5, j ≠ k → Prime (φk (lowerA4 (polyFn P) j))) →
    (∀ j : Fin 5, j ≠ k → ¬ φk (lowerA4 (polyFn P) j) ∣ φk (lowerB4 (polyFn P) j)) →
    (∀ a b : Fin 5, a ≠ k → b ≠ k → a ≠ b →
      ¬ φk (lowerA4 (polyFn P) a) ∣ φk (lowerA4 (polyFn P) b)) →
    (-(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) +
      ∑ j ∈ (Finset.univ.erase i).erase k,
        C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
          ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l)) = 0 →
    False := by
  have hQ := h.isQuadric
  intro φk hprime hndvdB hndvdL hRbar
  have hzero := elimVarHom_eq_zero_iff (totalDegree_lowerA4_le hQ k) hcy
  have hs_row : ∀ j ∈ (Finset.univ.erase i).erase k, sCoeff P (dIdx i k) (dIdx i j) = 0 := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have h1 : φk (lowerA4 (polyFn P) j) ∣
        C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
          ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := by
      have hd0 : φk (lowerA4 (polyFn P) j) ∣
          (-(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) +
            ∑ m ∈ (Finset.univ.erase i).erase k,
              C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
                ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l)) := by
        rw [hRbar]; exact dvd_zero _
      rw [← Finset.add_sum_erase _ _ hj] at hd0
      have hpart1 : φk (lowerA4 (polyFn P) j) ∣
          -(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) :=
        dvd_neg.mpr (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj) _)
      have hpart2 : φk (lowerA4 (polyFn P) j) ∣
          ∑ m ∈ ((Finset.univ.erase i).erase k).erase j,
            C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
              ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l) :=
        Finset.dvd_sum fun m hm ↦ dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hm).1, hj⟩)) _
      have hsub := dvd_sub (dvd_sub hd0 hpart1) hpart2
      have hsimp : (-(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) +
          (C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
            ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) +
            ∑ m ∈ ((Finset.univ.erase i).erase k).erase j,
              C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
                ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l))) -
          -(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) -
          ∑ m ∈ ((Finset.univ.erase i).erase k).erase j,
            C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
              ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l) =
          C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
            ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := by ring
      rwa [hsimp] at hsub
    have hp := hprime j hjk
    have hnot_prod : ¬ φk (lowerA4 (polyFn P) j) ∣
        ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := fun hdp ↦ by
      obtain ⟨l, hl, hjl⟩ := (hp.dvd_finsetProd_iff _).mp hdp
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      exact hndvdL j l hjk hlk (Ne.symm hlj) hjl
    have h2 := (hp.dvd_or_dvd h1).resolve_right hnot_prod
    have h3 := (hp.dvd_or_dvd h2).resolve_right (hndvdB j hjk)
    by_contra hsne
    exact hp.not_isUnit (isUnit_of_dvd_unit h3 ((isUnit_iff_ne_zero.mpr hsne).map C))
  have hsum0 : (∑ j ∈ (Finset.univ.erase i).erase k,
      C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
        ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hs_row j hj, map_zero, zero_mul, zero_mul]
  rw [hsum0, add_zero, neg_eq_zero] at hRbar
  have hprod_ne : (∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ (hprime l (Finset.mem_erase.mp hl).1).ne_zero
  have hφC0 : φk (upperC P i k) = 0 := (mul_eq_zero.mp hRbar).resolve_right hprod_ne
  have hC0 : upperC P i k = 0 := by
    have hdvd := (hzero _).mp hφC0
    by_contra hne
    obtain ⟨μ, hμ0, hμ⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hL_prime k)
      (totalDegree_lowerA4_le hQ k) (totalDegree_upperC_le P i k) hne hdvd
    have h1 := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦ p.coeff (Finsupp.single (missPair i k hik) 1)) hμ
    rw [coeff_upperC_of_val_false P i k (missPair_val_left hik), coeff_C_mul,
      coeff_lowerA4_missPair hQ hik] at h1
    exact (mul_ne_zero hμ0 hrki) h1.symm
  let n₀ := dIdx i k
  have hlin0 : linCoeff P (lagW3 n₀) = 0 := by
    have h1 := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦ p.coeff 0) hC0
    rw [coeff_zero_upperC P i k, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1; exact h1
  have hquad0 : ∀ w : Vertex 4, quadCoeff P (lagW3 n₀) w = 0 := by
    intro w
    rcases vertex4_cases w with hle | ⟨m, rfl⟩ | rfl
    · have h1 := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦
        p.coeff (Finsupp.single (upperInit i w hle) 1)) hC0
      rw [coeff_upperC_upperInit P i k hle, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      exact h1
    · by_cases hmn : m = n₀
      · subst hmn; exact quadCoeff_self P _
      · let j := i.succAbove m
        have hji : j ≠ i := Fin.succAbove_ne i m
        have hjk : j ≠ k := fun h' ↦ hmn (by rw [← dIdx_succAbove i m]; change dIdx i j = n₀; rw [h'])
        have hj_mem : j ∈ (Finset.univ.erase i).erase k :=
          Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
        have := hs_row j hj_mem
        rwa [dIdx_succAbove] at this
    · rw [quadCoeff_symm]; exact hrik
  have hpd0 : pderiv (lagW3 n₀) P = 0 := by
    rw [pderiv_eq_of_isQuadric hQ (lagW3 n₀), hlin0, map_zero, zero_add]
    exact Finset.sum_eq_zero fun w _ ↦ by rw [hquad0 w, map_zero, zero_mul]
  have hdeg_pos : 0 < P.degreeOf (lagW3 n₀) :=
    Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport (lagW3 n₀)))
  have hdeg1 : P.degreeOf (lagW3 n₀) = 1 := by have := hQ.1 (lagW3 n₀); omega
  obtain ⟨d, hd_mem, hd_val⟩ : ∃ d ∈ P.support, d (lagW3 n₀) = 1 := by
    rw [MvPolynomial.degreeOf_eq_sup] at hdeg1
    have hne : P.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hdeg1; simp at hdeg1
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup P.support hne (fun m ↦ m (lagW3 n₀))
    exact ⟨d, hd, by omega⟩
  let d' : Vertex 4 →₀ ℕ := d - Finsupp.single (lagW3 n₀) 1
  have hd_eq : d' + Finsupp.single (lagW3 n₀) 1 = d := by
    ext w; by_cases hw : w = lagW3 n₀
    · subst hw; simp [d', hd_val]
    · simp [d', hw]
  have hcoeff0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff d') hpd0
  rw [coeff_pderiv, hd_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff0
  have hpos_cast : ((d' (lagW3 n₀) : ℕ) + 1 : K) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (d' (lagW3 n₀))
  exact mem_support_iff.mp hd_mem ((mul_eq_zero.mp hcoeff0).resolve_right hpos_cast)


private theorem zeroLayer_all_active {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0)
    (hr_ne : ∃ n : Fin 4, rCoeff P n ≠ 0)
    (hr_sum : ∑ n : Fin 4, rCoeff P n = 0)
    (hr2 : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ rCoeff P n₁ ≠ 0 ∧ rCoeff P n₂ ≠ 0)
    (hL_ne : ∀ i : Fin 5, lowerA4 (polyFn P) i ≠ 0)
    (hL_prime : ∀ i : Fin 5, Prime (lowerA4 (polyFn P) i))
    (hL_not_dvd : ∀ {i j : Fin 5}, i ≠ j → ¬ lowerA4 (polyFn P) i ∣ lowerA4 (polyFn P) j)
    (hcross : ∀ i j : Fin 5,
      upperB4 (polyFn P) i * upperA4 (polyFn P) j =
      upperB4 (polyFn P) j * upperA4 (polyFn P) i)
    (k : Fin 5) : ∃ i : Fin 5, i ≠ k ∧ rCoeff P (dIdx i k) ≠ 0 := by
  have hQ := h.isQuadric
  by_contra hinact
  push Not at hinact
  have htr_k : ∀ (i j : Fin 5), i ≠ k → j ≠ k → i ≠ j →
      ∀ (a b c : K), C a * lowerA4 (polyFn P) k + C b * lowerA4 (polyFn P) i +
        C c * lowerA4 (polyFn P) j = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro i j hik hjk hij a b c hrel
    let lam : Fin 5 → K := fun l ↦ if l = k then a else if l = i then b else if l = j then c else 0
    have hsum : ∑ l : Fin 5, C (lam l) * lowerA4 (polyFn P) l = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hj_mem : j ∈ (Finset.univ.erase k).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ l ∈ ((Finset.univ.erase k).erase i).erase j, C (lam l) * lowerA4 (polyFn P) l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hlj := (Finset.mem_erase.mp hl).1
          have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlk := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
          simp [lam, hlk, hli, hlj]
      rw [hrest, add_zero]
      simp only [lam, ite_true, hik, hjk, hij, Ne.symm hij, ite_false]
      linear_combination hrel
    have hlam0 : lam = 0 := by
      by_contra hne
      have hker := isHighKernel_of_sum_lowerA4_eq_zero hQ hsum
      rcases highKernel_cases hr_ne hr_sum hker hne with
        ⟨_, α, _, hα, _, hlamEq⟩ |
        ⟨ρ, α, hρ, hα, hrEq, hlamEq⟩ |
        ⟨ρ, α, hρ, hα, hrEq, hlamEq⟩ |
        ⟨ρ, α, hρ, hα, hrEq, hlamEq⟩
      · have hcard : ({k, i, j} : Finset (Fin 5)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        obtain ⟨m, hm⟩ : ∃ m : Fin 5, m ∉ ({k, i, j} : Finset (Fin 5)) := by
          by_contra hall; push Not at hall
          have heq := Finset.eq_univ_iff_forall.mpr hall
          rw [heq, Finset.card_univ, Fintype.card_fin] at hcard; omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hm0 : lam m = 0 := by simp [lam, hm.1, hm.2.1, hm.2.2]
        rw [hlamEq] at hm0; fin_cases m <;> simp [hα] at hm0
      · have hk34 : k = 3 ∨ k = 4 := by
          fin_cases k
          · exact absurd (by simpa [dIdx, hrEq] using hinact 1 (by decide)) hρ
          · exact absurd (by simpa [dIdx, hrEq] using hinact 0 (by decide)) hρ
          · exact absurd (by simpa [dIdx, hrEq] using hinact 0 (by decide)) (neg_ne_zero.mpr hρ)
          · left; rfl
          · right; rfl
        have hsub : ({0, 1, 2} : Finset (Fin 5)) ⊆ {i, j} := by
          intro m hm
          have hmk : m ≠ k := by
            rcases hk34 with rfl | rfl <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> decide)
          have hmne : lam m ≠ 0 := by
            rw [hlamEq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp [hα]
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hmne (by simp [lam, hmk, hnot.1, hnot.2])
        have hcard := Finset.card_le_card hsub
        have h3 : ({0, 1, 2} : Finset (Fin 5)).card = 3 := by decide
        have h2' : ({i, j} : Finset (Fin 5)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hk04 : k = 0 ∨ k = 4 := by
          fin_cases k
          · left; rfl
          · exact absurd (by simpa [dIdx, hrEq] using hinact 2 (by decide)) hρ
          · exact absurd (by simpa [dIdx, hrEq] using hinact 0 (by decide)) hρ
          · exact absurd (by simpa [dIdx, hrEq] using hinact 0 (by decide)) (neg_ne_zero.mpr hρ)
          · right; rfl
        have hsub : ({1, 2, 3} : Finset (Fin 5)) ⊆ {i, j} := by
          intro m hm
          have hmk : m ≠ k := by
            rcases hk04 with rfl | rfl <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> decide)
          have hmne : lam m ≠ 0 := by
            rw [hlamEq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp [hα]
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hmne (by simp [lam, hmk, hnot.1, hnot.2])
        have hcard := Finset.card_le_card hsub
        have h3 : ({1, 2, 3} : Finset (Fin 5)).card = 3 := by decide
        have h2' : ({i, j} : Finset (Fin 5)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
      · have hk01 : k = 0 ∨ k = 1 := by
          fin_cases k
          · left; rfl
          · right; rfl
          · exact absurd (by simpa [dIdx, hrEq] using hinact 3 (by decide)) hρ
          · exact absurd (by simpa [dIdx, hrEq] using hinact 0 (by decide)) hρ
          · exact absurd (by simpa [dIdx, hrEq] using hinact 0 (by decide)) (neg_ne_zero.mpr hρ)
        have hsub : ({2, 3, 4} : Finset (Fin 5)) ⊆ {i, j} := by
          intro m hm
          have hmk : m ≠ k := by
            rcases hk01 with rfl | rfl <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton] at hm; rcases hm with rfl | rfl | rfl <;> decide)
          have hmne : lam m ≠ 0 := by
            rw [hlamEq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> simp [hα]
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hmne (by simp [lam, hmk, hnot.1, hnot.2])
        have hcard := Finset.card_le_card hsub
        have h3 : ({2, 3, 4} : Finset (Fin 5)).card = 3 := by decide
        have h2' : ({i, j} : Finset (Fin 5)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        omega
    refine ⟨by simpa [lam] using congrFun hlam0 k,
      by simpa [lam, hik] using congrFun hlam0 i,
      by simpa [lam, hjk, Ne.symm hij] using congrFun hlam0 j⟩
  obtain ⟨y, hcy, hMk_ne, hprime, hndvdB, hndvdL⟩ := zeroLayer_triple_setup h hA hr_ne hr2 hL_ne hL_prime hL_not_dvd k htr_k
  let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
    (restPoly (lowerA4 (polyFn P) k) y)
  obtain ⟨n₀, hn₀⟩ := hr_ne
  let i := k.succAbove n₀
  have hik : i ≠ k := Fin.succAbove_ne k n₀
  have hrki : rCoeff P (dIdx k i) ≠ 0 := by rwa [dIdx_succAbove]
  have hUk_ne : φk (upperA4 (polyFn P) k) ≠ 0 := by
    intro h0
    have hup := congrArg φk (upperA4_eq_quadric hQ hL_ne k)
    rw [h0, map_sub, map_mul, map_prod, map_sum] at hup
    have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
    have hd0 : φk (lowerA4 (polyFn P) i) ∣
        (φk (upperRawSlope P k) * ∏ l ∈ Finset.univ.erase k, φk (lowerA4 (polyFn P) l) -
          ∑ j ∈ Finset.univ.erase k,
            φk (C (rCoeff P (dIdx k j)) * lowerB4 (polyFn P) j *
              ∏ l ∈ (Finset.univ.erase k).erase j, lowerA4 (polyFn P) l)) := by
      rw [← hup]; exact dvd_zero _
    rw [← Finset.add_sum_erase _ _ hi_mem] at hd0
    have hp1 : φk (lowerA4 (polyFn P) i) ∣
        φk (upperRawSlope P k) * ∏ l ∈ Finset.univ.erase k, φk (lowerA4 (polyFn P) l) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi_mem) _
    have hp2 : φk (lowerA4 (polyFn P) i) ∣
        ∑ j ∈ (Finset.univ.erase k).erase i,
          φk (C (rCoeff P (dIdx k j)) * lowerB4 (polyFn P) j *
            ∏ l ∈ (Finset.univ.erase k).erase j, lowerA4 (polyFn P) l) :=
      Finset.dvd_sum fun j hj ↦ by
        rw [map_mul, map_prod]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, hi_mem⟩)) _
    have hterm : φk (lowerA4 (polyFn P) i) ∣
        C (rCoeff P (dIdx k i)) * φk (lowerB4 (polyFn P) i) *
          ∏ l ∈ (Finset.univ.erase k).erase i, φk (lowerA4 (polyFn P) l) := by
      have hsub := dvd_sub (dvd_sub hp1 hd0) hp2
      have hsimp : φk (upperRawSlope P k) * (∏ l ∈ Finset.univ.erase k, φk (lowerA4 (polyFn P) l)) -
          (φk (upperRawSlope P k) * (∏ l ∈ Finset.univ.erase k, φk (lowerA4 (polyFn P) l)) -
            (φk (C (rCoeff P (dIdx k i)) * lowerB4 (polyFn P) i *
              ∏ l ∈ (Finset.univ.erase k).erase i, lowerA4 (polyFn P) l) +
            ∑ j ∈ (Finset.univ.erase k).erase i,
              φk (C (rCoeff P (dIdx k j)) * lowerB4 (polyFn P) j *
                ∏ l ∈ (Finset.univ.erase k).erase j, lowerA4 (polyFn P) l))) -
          ∑ j ∈ (Finset.univ.erase k).erase i,
            φk (C (rCoeff P (dIdx k j)) * lowerB4 (polyFn P) j *
              ∏ l ∈ (Finset.univ.erase k).erase j, lowerA4 (polyFn P) l) =
          C (rCoeff P (dIdx k i)) * φk (lowerB4 (polyFn P) i) *
            ∏ l ∈ (Finset.univ.erase k).erase i, φk (lowerA4 (polyFn P) l) := by
        simp only [map_mul, map_prod, φk, elimVarHom_C]; ring
      rwa [hsimp] at hsub
    have hp := hprime i hik
    have hnot_prod : ¬ φk (lowerA4 (polyFn P) i) ∣
        ∏ l ∈ (Finset.univ.erase k).erase i, φk (lowerA4 (polyFn P) l) := fun hdp ↦ by
      obtain ⟨l, hl, hil⟩ := (hp.dvd_finsetProd_iff _).mp hdp
      exact hndvdL i l hik (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        (Ne.symm (Finset.mem_erase.mp hl).1) hil
    have h1 := (hp.dvd_or_dvd hterm).resolve_right hnot_prod
    have h2 := (hp.dvd_or_dvd h1).resolve_right (hndvdB i hik)
    exact hp.not_isUnit (isUnit_of_dvd_unit h2 ((isUnit_iff_ne_zero.mpr hrki).map C))
  have hcr := congrArg φk (hcross i k)
  obtain ⟨hAi, hBi⟩ := elimVarHom_upper_of_ne hQ hL_ne hik hcy
  rw [map_mul, map_mul, hAi, hBi, hinact i hik, map_zero, zero_mul, zero_mul, neg_zero, mul_zero] at hcr
  have hRbar0 : (-(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) +
      ∑ j ∈ (Finset.univ.erase i).erase k,
        C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
          ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l)) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hcr).resolve_right hUk_ne)).resolve_left hMk_ne
  exact zeroLayer_kill_triple h hL_prime k i hik (hinact i hik) hrki y hcy hprime hndvdB hndvdL hRbar0


/-- **Z2 (Zero-layer final exclusion)**: over any field `K` of characteristic zero, an irreducible,
full-support, consistent multiaffine quadric `P` cannot have `layerPoly P = 0`. -/
theorem layerPoly_ne_zero {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) : layerPoly P ≠ 0 := by
  intro hF
  have hQ := h.isQuadric
  have hMA := multiAffine4_polyFn h.multiAffine
  obtain ⟨hA, hB⟩ := layerA_and_layerB_eq_zero_of_layerPoly_eq_zero hQ hF
  have hr_ne : ∃ n : Fin 4, rCoeff P n ≠ 0 := by
    by_contra hall; push Not at hall
    exact zeroLayer_r_eq_zero_false h hA hall
  have hr_sum : ∑ n : Fin 4, rCoeff P n = 0 := sum_rCoeff_eq_zero_of_layerA_zero hQ hA
  have hr2 : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ rCoeff P n₁ ≠ 0 ∧ rCoeff P n₂ ≠ 0 := by
    obtain ⟨n₁, hn₁⟩ := hr_ne
    by_contra hall; push Not at hall
    have hsum1 : ∑ n : Fin 4, rCoeff P n = rCoeff P n₁ := by
      rw [Finset.sum_eq_single n₁]
      · intro n _ hnn; exact hall n₁ n hnn.symm hn₁
      · intro h'; exact absurd (Finset.mem_univ n₁) h'
    rw [hr_sum] at hsum1; exact hn₁ hsum1.symm
  have hL_ne : ∀ i : Fin 5, lowerA4 (polyFn P) i ≠ 0 :=
    lowerA4_ne_zero_of_consistent5 hMA h.consistent
  have hL_prime : ∀ i : Fin 5, Prime (lowerA4 (polyFn P) i) := by
    intro i
    obtain ⟨n₀, hn₀⟩ := hr_ne
    refine prime_of_totalDegree_le_one (totalDegree_lowerA4_le hQ i)
      (y := missPair (i.succAbove n₀) i (Fin.succAbove_ne i n₀)) ?_
    rw [coeff_lowerA4_missPair hQ (Fin.succAbove_ne i n₀), dIdx_succAbove]; exact hn₀
  have hL_not_dvd : ∀ {i j : Fin 5}, i ≠ j → ¬ lowerA4 (polyFn P) i ∣ lowerA4 (polyFn P) j := by
    intro i j hij hdvd
    obtain ⟨c, _, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hL_prime i)
      (totalDegree_lowerA4_le hQ i) (totalDegree_lowerA4_le hQ j) (hL_ne j) hdvd
    let lam : Fin 5 → K := fun l ↦ if l = j then 1 else if l = i then -c else 0
    have hsum : ∑ l : Fin 5, C (lam l) * lowerA4 (polyFn P) l = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hrest : ∑ l ∈ (Finset.univ.erase j).erase i, C (lam l) * lowerA4 (polyFn P) l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          simp [lam, (Finset.mem_erase.mp hl).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1]
      rw [hrest, add_zero]
      simp only [lam, ite_true, hij, Ne.symm hij, ite_false, map_one, one_mul, map_neg, hc]
      ring
    have hker := isHighKernel_of_sum_lowerA4_eq_zero hQ hsum
    have hlam0 := highKernel_pair_indep hr_ne hr_sum hker (a := i) (b := j)
      (fun l hli hlj ↦ by simp [lam, hli, hlj])
    have hj1 : lam j = 1 := by simp [lam]
    rw [hlam0] at hj1; exact zero_ne_one hj1
  have hcross : ∀ i j : Fin 5,
      upperB4 (polyFn P) i * upperA4 (polyFn P) j =
      upperB4 (polyFn P) j * upperA4 (polyFn P) i := fun i j ↦
    sub_eq_zero.mp (crossPoly4_eq_zero_of_consistent5 hMA h.consistent i j)
  have hr0_ne : rCoeff P 0 ≠ 0 := by
    obtain ⟨i, hi0, hri⟩ := zeroLayer_all_active h hA hr_ne hr_sum hr2 hL_ne hL_prime hL_not_dvd hcross 0
    have hd : dIdx i 0 = 0 := by fin_cases i <;> first | exact absurd rfl hi0 | rfl
    rwa [hd] at hri
  have hr3_ne : rCoeff P 3 ≠ 0 := by
    obtain ⟨i, hi4, hri⟩ := zeroLayer_all_active h hA hr_ne hr_sum hr2 hL_ne hL_prime hL_not_dvd hcross 4
    have hd : dIdx i 4 = 3 := by fin_cases i <;> first | exact absurd rfl hi4 | rfl
    rwa [hd] at hri
  have hall_triples_indep : ∀ (k i j : Fin 5), i ≠ k → j ≠ k → i ≠ j →
      ∀ (a b c : K), C a * lowerA4 (polyFn P) k + C b * lowerA4 (polyFn P) i +
        C c * lowerA4 (polyFn P) j = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
    intro k i j hik hjk hij a b c hrel
    let lam : Fin 5 → K := fun l ↦ if l = k then a else if l = i then b else if l = j then c else 0
    have hsum : ∑ l : Fin 5, C (lam l) * lowerA4 (polyFn P) l = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have hi_mem : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem]
      have hj_mem : j ∈ (Finset.univ.erase k).erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : ∑ l ∈ ((Finset.univ.erase k).erase i).erase j, C (lam l) * lowerA4 (polyFn P) l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hlj := (Finset.mem_erase.mp hl).1
          have hli := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hlk := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).2).1
          simp [lam, hlk, hli, hlj]
      rw [hrest, add_zero]
      simp only [lam, ite_true, hik, hjk, hij, Ne.symm hij, ite_false]
      linear_combination hrel
    have hlam0 : lam = 0 := by
      by_contra hne
      have hker := isHighKernel_of_sum_lowerA4_eq_zero hQ hsum
      rcases highKernel_cases hr_ne hr_sum hker hne with
        ⟨_, α, _, hα, _, hlamEq⟩ |
        ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩
      · have hcard : ({k, i, j} : Finset (Fin 5)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        obtain ⟨m, hm⟩ : ∃ m : Fin 5, m ∉ ({k, i, j} : Finset (Fin 5)) := by
          by_contra hall; push Not at hall
          have heq := Finset.eq_univ_iff_forall.mpr hall
          rw [heq, Finset.card_univ, Fintype.card_fin] at hcard; omega
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        have hm0 : lam m = 0 := by simp [lam, hm.1, hm.2.1, hm.2.2]
        rw [hlamEq] at hm0; fin_cases m <;> simp [hα] at hm0
      · exact hr3_ne (by simpa using congrFun hrEq 3)
      · exact hr0_ne (by simpa using congrFun hrEq 0)
      · exact hr0_ne (by simpa using congrFun hrEq 0)
    refine ⟨by simpa [lam] using congrFun hlam0 k,
      by simpa [lam, hik] using congrFun hlam0 i,
      by simpa [lam, hjk, Ne.symm hij] using congrFun hlam0 j⟩
  -- Step 3 (§5): ALL four `rCoeff P n ≠ 0`!
  have hr_all : ∀ n : Fin 4, rCoeff P n ≠ 0 := by
    intro n hrn
    let k : Fin 5 := n.succ
    have h0k : (0 : Fin 5) ≠ k := (Fin.succ_ne_zero n).symm
    have hd0k : dIdx 0 k = n := by fin_cases n <;> rfl
    have hdk0 : dIdx k 0 = 0 := by fin_cases n <;> rfl
    obtain ⟨l, hlk, hrlk⟩ := zeroLayer_all_active h hA hr_ne hr_sum hr2 hL_ne hL_prime hL_not_dvd hcross k
    obtain ⟨y, hcy, hMk_ne, hprime, hndvdB, hndvdL⟩ := zeroLayer_triple_setup h hA hr_ne hr2 hL_ne hL_prime hL_not_dvd k (hall_triples_indep k)
    let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y)
    have hcr := congrArg φk (hcross 0 l)
    obtain ⟨hA0, hB0⟩ := elimVarHom_upper_of_ne hQ hL_ne h0k hcy
    obtain ⟨hAl, _⟩ := elimVarHom_upper_of_ne hQ hL_ne hlk hcy
    rw [map_mul, map_mul, hA0, hB0, hAl, hd0k, hrn, map_zero, zero_mul, zero_mul, neg_zero, mul_zero] at hcr
    have hAl_ne : -(C (rCoeff P (dIdx l k)) * φk (lowerB4 (polyFn P) k) *
        ∏ m ∈ (Finset.univ.erase l).erase k, φk (lowerA4 (polyFn P) m)) ≠ 0 := by
      refine neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by simp [hrlk]) hMk_ne) ?_)
      exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hprime m (Finset.mem_erase.mp hm).1).ne_zero
    have hRbar0 : (-(φk (upperC P 0 k) * ∏ m ∈ (Finset.univ.erase 0).erase k, φk (lowerA4 (polyFn P) m)) +
        ∑ j ∈ (Finset.univ.erase 0).erase k,
          C (sCoeff P (dIdx 0 k) (dIdx 0 j)) * φk (lowerB4 (polyFn P) j) *
            ∏ m ∈ ((Finset.univ.erase 0).erase k).erase j, φk (lowerA4 (polyFn P) m)) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcr).resolve_right hAl_ne)).resolve_left hMk_ne
    exact zeroLayer_kill_triple h hL_prime k 0 h0k (by rwa [hd0k]) (by rwa [hdk0]) y hcy hprime hndvdB hndvdL hRbar0
  -- Step 4 (§6): Kill all `sCoeff P a b = 0`!
  have hs_all : ∀ a b : Fin 4, sCoeff P a b = 0 := by
    have hs_triple : ∀ k i l : Fin 5, i ≠ k → l ≠ k → i ≠ l →
        sCoeff P (dIdx l k) (dIdx l i) = 0 := by
      intro k i l hik hlk hil
      obtain ⟨y, hcy, hMk_ne, hprime, hndvdB, hndvdL⟩ := zeroLayer_triple_setup h hA hr_ne hr2 hL_ne hL_prime hL_not_dvd k (hall_triples_indep k)
      let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y)
      obtain ⟨hAi, hBi⟩ := elimVarHom_upper_of_ne hQ hL_ne hik hcy
      obtain ⟨hAl, hBl⟩ := elimVarHom_upper_of_ne hQ hL_ne hlk hcy
      have hcr := congrArg φk (hcross i l)
      rw [map_mul, map_mul, hBi, hAl, hBl, hAi] at hcr
      have hi_in_lk : i ∈ (Finset.univ.erase l).erase k :=
        Finset.mem_erase.mpr ⟨hik, Finset.mem_erase.mpr ⟨hil, Finset.mem_univ i⟩⟩
      have hl_in_ik : l ∈ (Finset.univ.erase i).erase k :=
        Finset.mem_erase.mpr ⟨hlk, Finset.mem_erase.mpr ⟨Ne.symm hil, Finset.mem_univ l⟩⟩
      have hprod_lk : ∏ m ∈ (Finset.univ.erase l).erase k, φk (lowerA4 (polyFn P) m) =
          φk (lowerA4 (polyFn P) i) * ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) :=
        (Finset.mul_prod_erase _ _ hi_in_lk).symm
      have hprod_ik : ∏ m ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) m) =
          φk (lowerA4 (polyFn P) l) * ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) := by
        rw [← Finset.mul_prod_erase _ _ hl_in_ik,
          Finset.erase_right_comm (s := Finset.univ.erase i) (a := k) (b := l),
          Finset.erase_right_comm (s := Finset.univ) (a := i) (b := l),
          Finset.erase_right_comm (s := Finset.univ.erase l) (a := i) (b := k)]
      rw [hprod_lk, hprod_ik] at hcr
      let Rbar_i := -(φk (upperC P i k) * (φk (lowerA4 (polyFn P) l) *
          ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) +
        ∑ j ∈ (Finset.univ.erase i).erase k,
          C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
            ∏ m ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) m)
      let Rbar_l := -(φk (upperC P l k) * (φk (lowerA4 (polyFn P) i) *
          ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) +
        ∑ j ∈ (Finset.univ.erase l).erase k,
          C (sCoeff P (dIdx l k) (dIdx l j)) * φk (lowerB4 (polyFn P) j) *
            ∏ m ∈ ((Finset.univ.erase l).erase k).erase j, φk (lowerA4 (polyFn P) m)
      have hfac : (-(φk (lowerB4 (polyFn P) k) ^ 2 *
            ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) *
          (C (rCoeff P (dIdx l k)) * φk (lowerA4 (polyFn P) i) * Rbar_i -
            C (rCoeff P (dIdx i k)) * φk (lowerA4 (polyFn P) l) * Rbar_l) = 0 := by
        linear_combination hcr
      have hprod_ne : (∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦
          (hprime m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1).ne_zero
      have hcancel : C (rCoeff P (dIdx l k)) * φk (lowerA4 (polyFn P) i) * Rbar_i =
          C (rCoeff P (dIdx i k)) * φk (lowerA4 (polyFn P) l) * Rbar_l :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
          (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hMk_ne) hprod_ne)))
      have hp := hprime i hik
      have hdvd_rhs : φk (lowerA4 (polyFn P) i) ∣
          C (rCoeff P (dIdx i k)) * φk (lowerA4 (polyFn P) l) * Rbar_l :=
        ⟨C (rCoeff P (dIdx l k)) * Rbar_i, by rw [← hcancel]; ring⟩
      have hdvd_Rl : φk (lowerA4 (polyFn P) i) ∣ Rbar_l :=
        (hp.dvd_or_dvd hdvd_rhs).resolve_left fun h0 ↦ by
          rcases hp.dvd_or_dvd h0 with hr0 | hli
          · exact hp.not_isUnit (isUnit_of_dvd_unit hr0 ((isUnit_iff_ne_zero.mpr (hr_all _)).map C))
          · exact hndvdL i l hik hlk hil hli
      have hterm : φk (lowerA4 (polyFn P) i) ∣
          C (sCoeff P (dIdx l k) (dIdx l i)) * φk (lowerB4 (polyFn P) i) *
            ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) := by
        have hpart1 : φk (lowerA4 (polyFn P) i) ∣
            -(φk (upperC P l k) * (φk (lowerA4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) :=
          ⟨-(φk (upperC P l k) * ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m)), by ring⟩
        have hpart2 : φk (lowerA4 (polyFn P) i) ∣
            ∑ j ∈ ((Finset.univ.erase l).erase k).erase i,
              C (sCoeff P (dIdx l k) (dIdx l j)) * φk (lowerB4 (polyFn P) j) *
                ∏ m ∈ ((Finset.univ.erase l).erase k).erase j, φk (lowerA4 (polyFn P) m) :=
          Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
            (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, hi_in_lk⟩)) _
        have hsub := dvd_sub (dvd_sub hdvd_Rl hpart1) hpart2
        have hsplit : Rbar_l =
            -(φk (upperC P l k) * (φk (lowerA4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) +
            (C (sCoeff P (dIdx l k) (dIdx l i)) * φk (lowerB4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) +
            ∑ j ∈ ((Finset.univ.erase l).erase k).erase i,
              C (sCoeff P (dIdx l k) (dIdx l j)) * φk (lowerB4 (polyFn P) j) *
                ∏ m ∈ ((Finset.univ.erase l).erase k).erase j, φk (lowerA4 (polyFn P) m)) := by
          simp only [Rbar_l]; rw [← Finset.add_sum_erase _ _ hi_in_lk]
        rw [hsplit] at hsub
        have hsimp : (-(φk (upperC P l k) * (φk (lowerA4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) +
            (C (sCoeff P (dIdx l k) (dIdx l i)) * φk (lowerB4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) +
            ∑ j ∈ ((Finset.univ.erase l).erase k).erase i,
              C (sCoeff P (dIdx l k) (dIdx l j)) * φk (lowerB4 (polyFn P) j) *
                ∏ m ∈ ((Finset.univ.erase l).erase k).erase j, φk (lowerA4 (polyFn P) m))) -
            -(φk (upperC P l k) * (φk (lowerA4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m))) -
            ∑ j ∈ ((Finset.univ.erase l).erase k).erase i,
              C (sCoeff P (dIdx l k) (dIdx l j)) * φk (lowerB4 (polyFn P) j) *
                ∏ m ∈ ((Finset.univ.erase l).erase k).erase j, φk (lowerA4 (polyFn P) m) =
            C (sCoeff P (dIdx l k) (dIdx l i)) * φk (lowerB4 (polyFn P) i) *
              ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) := by ring
        rwa [hsimp] at hsub
      have hnot_prod : ¬ φk (lowerA4 (polyFn P) i) ∣
          ∏ m ∈ ((Finset.univ.erase l).erase k).erase i, φk (lowerA4 (polyFn P) m) := fun hdp ↦ by
        obtain ⟨m, hm, him⟩ := (hp.dvd_finsetProd_iff _).mp hdp
        have hmi := (Finset.mem_erase.mp hm).1
        have hmk := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
        exact hndvdL i m hik hmk (Ne.symm hmi) him
      have h1 := (hp.dvd_or_dvd hterm).resolve_right hnot_prod
      have h2 := (hp.dvd_or_dvd h1).resolve_right (hndvdB i hik)
      by_contra hsne
      exact hp.not_isUnit (isUnit_of_dvd_unit h2 ((isUnit_iff_ne_zero.mpr hsne).map C))
    intro a b
    by_cases hab : a = b
    · subst hab; exact sCoeff_self P a
    · let k := (0 : Fin 5).succAbove a
      let i := (0 : Fin 5).succAbove b
      have h0k : k ≠ 0 := Fin.succAbove_ne 0 a
      have h0i : i ≠ 0 := Fin.succAbove_ne 0 b
      have hik : i ≠ k := fun heq ↦ hab (Fin.succAbove_right_injective heq.symm)
      have := hs_triple k i 0 hik (Ne.symm h0k) h0i
      rwa [dIdx_succAbove, dIdx_succAbove] at this
  -- Step 5 (§7): Bottom-row contradiction via `fullTriple_bottom_row`!
  obtain ⟨κ, hκ_ne, hbot_row⟩ := fullTriple_bottom_row h hF hr_all
  obtain ⟨y, hcy, hM0_ne, hprime, _, _⟩ := zeroLayer_triple_setup h hA hr_ne hr2 hL_ne hL_prime hL_not_dvd 0 (hall_triples_indep 0)
  let φ0 := elimVarHom y ((lowerA4 (polyFn P) 0).coeff (Finsupp.single y 1))
    (restPoly (lowerA4 (polyFn P) 0) y)
  have hzero0 := elimVarHom_eq_zero_iff (totalDegree_lowerA4_le hQ 0) hcy
  have hrel0 : ∀ i l : Fin 5, i ≠ 0 → l ≠ 0 → i ≠ l →
      ∃ μ : K, C (rCoeff P (dIdx l 0)) * upperC P i 0 -
        C (rCoeff P (dIdx i 0)) * upperC P l 0 = C μ * lowerA4 (polyFn P) 0 := by
    intro i l hi0 hl0 hil
    obtain ⟨hAi, hBi⟩ := elimVarHom_upper_of_ne hQ hL_ne hi0 hcy
    obtain ⟨hAl, hBl⟩ := elimVarHom_upper_of_ne hQ hL_ne hl0 hcy
    have hs_i : (∑ j ∈ (Finset.univ.erase i).erase 0,
        C (sCoeff P (dIdx i 0) (dIdx i j)) * φ0 (lowerB4 (polyFn P) j) *
          ∏ m ∈ ((Finset.univ.erase i).erase 0).erase j, φ0 (lowerA4 (polyFn P) m)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hs_all, map_zero, zero_mul, zero_mul]
    have hs_l : (∑ j ∈ (Finset.univ.erase l).erase 0,
        C (sCoeff P (dIdx l 0) (dIdx l j)) * φ0 (lowerB4 (polyFn P) j) *
          ∏ m ∈ ((Finset.univ.erase l).erase 0).erase j, φ0 (lowerA4 (polyFn P) m)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hs_all, map_zero, zero_mul, zero_mul]
    rw [hs_i, add_zero] at hBi
    rw [hs_l, add_zero] at hBl
    have hcr := congrArg φ0 (hcross i l)
    rw [map_mul, map_mul, hBi, hAl, hBl, hAi] at hcr
    have hprod_ne_i : (∏ m ∈ (Finset.univ.erase i).erase 0, φ0 (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hprime m (Finset.mem_erase.mp hm).1).ne_zero
    have hprod_ne_l : (∏ m ∈ (Finset.univ.erase l).erase 0, φ0 (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ (hprime m (Finset.mem_erase.mp hm).1).ne_zero
    have hfac : (φ0 (lowerB4 (polyFn P) 0) ^ 2 *
          (∏ m ∈ (Finset.univ.erase i).erase 0, φ0 (lowerA4 (polyFn P) m)) *
          (∏ m ∈ (Finset.univ.erase l).erase 0, φ0 (lowerA4 (polyFn P) m))) *
        (C (rCoeff P (dIdx l 0)) * φ0 (upperC P i 0) -
          C (rCoeff P (dIdx i 0)) * φ0 (upperC P l 0)) = 0 := by
      linear_combination hcr
    have hφ0 : φ0 (C (rCoeff P (dIdx l 0)) * upperC P i 0 -
        C (rCoeff P (dIdx i 0)) * upperC P l 0) = 0 := by
      rw [map_sub, map_mul, map_mul, show φ0 (C _) = C _ from elimVarHom_C _ _ _ _,
        show φ0 (C _) = C _ from elimVarHom_C _ _ _ _]
      exact (mul_eq_zero.mp hfac).resolve_left
        (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hM0_ne) hprod_ne_i) hprod_ne_l)
    have hdvd := (hzero0 _).mp hφ0
    by_cases hsub0 : C (rCoeff P (dIdx l 0)) * upperC P i 0 -
        C (rCoeff P (dIdx i 0)) * upperC P l 0 = 0
    · exact ⟨0, by rw [hsub0, map_zero, zero_mul]⟩
    · have hsub_deg : (C (rCoeff P (dIdx l 0)) * upperC P i 0 -
          C (rCoeff P (dIdx i 0)) * upperC P l 0).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le
          ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_upperC_le]))
          ((totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_upperC_le])))
      obtain ⟨μ, _, hμ⟩ := eq_C_mul_of_prime_dvd_deg_le_one (hL_prime 0)
        (totalDegree_lowerA4_le hQ 0) hsub_deg hsub0 hdvd
      exact ⟨μ, hμ⟩
  obtain ⟨μ12, h12⟩ := hrel0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨μ32, h32⟩ := hrel0 3 2 (by decide) (by decide) (by decide)
  have hbot_le : Cube.weight (bot4V : Vertex 4) ≤ 2 := by decide
  let s1 : InitialVertex 4 := upperInit 1 bot4V hbot_le
  let s3 : InitialVertex 4 := upperInit 3 bot4V hbot_le
  have hs1_c : (upperC P 1 0).coeff (Finsupp.single s1 1) = κ * rCoeff P 0 := by
    rw [coeff_upperC_upperInit P 1 0 hbot_le, quadCoeff_symm, hbot_row]; rfl
  have hs1_2 : (upperC P 2 0).coeff (Finsupp.single s1 1) = 0 :=
    coeff_upperC_of_val_false P 2 0 (by simp [s1, upperInit_bot4V_val])
  have hμ12_ne : μ12 ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦ p.coeff (Finsupp.single s1 1)) h12
    rw [h0, map_zero, zero_mul, coeff_sub, coeff_C_mul, coeff_C_mul, hs1_c, hs1_2, mul_zero, sub_zero] at hc
    have hd : dIdx 2 0 = 0 := rfl
    rw [hd] at hc
    exact (mul_ne_zero hr0_ne (mul_ne_zero hκ_ne hr0_ne)) hc
  have hL0_s3 : (lowerA4 (polyFn P) 0).coeff (Finsupp.single s3 1) = 0 := by
    have hc := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦ p.coeff (Finsupp.single s3 1)) h12
    rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      coeff_upperC_of_val_false P 1 0 (by simp [s3, upperInit_bot4V_val]),
      coeff_upperC_of_val_false P 2 0 (by simp [s3, upperInit_bot4V_val]),
      mul_zero, mul_zero, sub_self] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_left hμ12_ne
  have hc32 := congrArg (fun p : MvPolynomial (InitialVertex 4) K ↦ p.coeff (Finsupp.single s3 1)) h32
  have hs3_3 : (upperC P 3 0).coeff (Finsupp.single s3 1) = κ * rCoeff P 0 := by
    rw [coeff_upperC_upperInit P 3 0 hbot_le, quadCoeff_symm, hbot_row]; rfl
  have hs3_2 : (upperC P 2 0).coeff (Finsupp.single s3 1) = 0 :=
    coeff_upperC_of_val_false P 2 0 (by simp [s3, upperInit_bot4V_val])
  rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, hs3_3, hs3_2, hL0_s3,
    mul_zero, sub_zero, mul_zero] at hc32
  have hd : dIdx 2 0 = 0 := rfl
  rw [hd] at hc32
  exact (mul_ne_zero hr0_ne (mul_ne_zero hκ_ne hr0_ne)) hc32

end FinalZ2

end IntegrableSystems.BHCC.Quadric
