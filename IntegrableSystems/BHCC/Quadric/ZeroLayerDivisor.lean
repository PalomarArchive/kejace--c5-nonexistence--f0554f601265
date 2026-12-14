module

public import IntegrableSystems.BHCC.Quadric.ZeroLayerBase

/-!
# Z0: Zero-layer exclusion when all top/triple couplings vanish

Formalization of `docs/conjectures/o1-zero-triple-divisor-exclusion.md`:
over any infinite field `K`, an irreducible, full-support, consistent multiaffine quadric `P`
cannot satisfy `layerA P = 0` and `∀ n : Fin 4, rCoeff P n = 0` (regardless of `layerB P` and
arbitrary triple-triple couplings `s_{nm}`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section Z0

variable {K : Type*} [Field K] [Infinite K]

local notation "𝓡" => MvPolynomial (Cube.InitialVertex 4) K

private def singleTrue4 (d : Fin 4) : Vertex 4 := fun i ↦ decide (i = d)

private theorem weight_singleTrue4 (d : Fin 4) : Cube.weight (singleTrue4 d) = 1 := by
  revert d; decide

private theorem weight_eq_one_iff (v : Vertex 4) :
    Cube.weight v = 1 ↔ ∃ d : Fin 4, v = singleTrue4 d := by
  revert v; decide

private theorem vars_aeval_subset' {K : Type*} [Field K] {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (f : σ → MvPolynomial τ K) (P : MvPolynomial σ K) :
    (aeval f P).vars ⊆ P.vars.biUnion fun u ↦ (f u).vars := by
  classical
  intro w hw
  rw [P.as_sum, map_sum] at hw
  obtain ⟨m, hm, hwm⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hw)
  rw [aeval_monomial, algebraMap_eq] at hwm
  have h1 := vars_mul _ _ hwm
  rw [vars_C, Finset.empty_union] at h1
  rw [Finsupp.prod] at h1
  have hprod : ∀ (s : Finset σ) (g : σ → MvPolynomial τ K),
      (∏ i ∈ s, g i).vars ⊆ s.biUnion fun i ↦ (g i).vars := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.biUnion_insert]
      intro z hz
      rcases Finset.mem_union.mp (vars_mul _ _ hz) with hza | hzs
      · exact Finset.mem_union_left _ hza
      · exact Finset.mem_union_right _ (ih hzs)
  obtain ⟨u, hum, hwu⟩ := Finset.mem_biUnion.mp (hprod m.support (fun i ↦ f i ^ m i) h1)
  have hpow : ∀ (e : ℕ) (g : MvPolynomial τ K), (g ^ e).vars ⊆ g.vars := by
    intro e g
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ]
      intro z hz
      rcases Finset.mem_union.mp (vars_mul _ _ hz) with h1 | h2
      · exact ih h1
      · exact h2
  refine Finset.mem_biUnion.mpr ⟨u, ?_, hpow (m u) (f u) hwu⟩
  exact (mem_vars_iff_mem_support u).mpr ⟨m, hm, hum⟩

private theorem mem_vars_rename_of_injective {K : Type*} [Field K] {σ τ : Type*}
    {e : σ → τ} (he : Function.Injective e) {p : MvPolynomial σ K} {x : σ} (hx : x ∈ p.vars) :
    e x ∈ (rename e p).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_rename_of_injective he]
  exact mem_vars_iff_degreeOf_ne_zero.mp hx

private theorem not_dvd_lowerA4_of_cut {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hA : layerA P = 0)
    (hsupp : ∃ v : Vertex 4, hCoeff P v ≠ 0)
    {i m : Fin 5} (him : i < m)
    (hcut : ∃ d : Fin 4, i.val ≤ d.val ∧ d.val < m.val ∧ ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true) :
    ¬ lowerA4 (polyFn P) i ∣ lowerA4 (polyFn P) m ∧
    ¬ lowerA4 (polyFn P) m ∣ lowerA4 (polyFn P) i := by
  have _ := hA; have _ := him
  classical
  obtain ⟨v₀, hv₀⟩ := hsupp
  have hv₀ne : v₀ ≠ top4V := fun heq ↦ hv₀ (by rw [heq, hCoeff_top4V])
  -- Prove that lowerA4 i and lowerA4 m cannot be nonzero scalar multiples of each other
  have hnot_prop : ∀ μ : K, μ ≠ 0 → lowerA4 (polyFn P) m ≠ C μ * lowerA4 (polyFn P) i := by
    intro μ hμ heq
    -- Then for every w : InitialVertex 4, coeff (single w 1) of lowerA4 m is nonzero iff that of lowerA4 i is nonzero.
    -- In particular, for any v with hCoeff P v ≠ 0:
    -- lowerInit i v has val m = false and hCoeff P (Fin.removeNth m (lowerInit i v).val) ≠ 0!
    have htransfer : ∀ v : Vertex 4, hCoeff P v ≠ 0 →
        (Fin.insertNth i false v : Vertex 5) m = false ∧
          hCoeff P (Fin.removeNth m (Fin.insertNth i false v : Vertex 5)) ≠ 0 := by
      intro v hv
      have hvne : v ≠ top4V := fun h' ↦ hv (by rw [h', hCoeff_top4V])
      have hcm : (lowerA4 (polyFn P) m).coeff (Finsupp.single (lowerInit i v hvne) 1) ≠ 0 := by
        rw [heq, coeff_C_mul, coeff_lowerA4_lowerInit h i hvne]
        exact mul_ne_zero hμ hv
      have hm_false : (lowerInit i v hvne).val m = false := by
        by_contra hm_true
        have hmt : (lowerInit i v hvne).val m = true := by
          cases hval : (lowerInit i v hvne).val m <;> simp_all
        exact hcm (coeff_lowerA4_of_val_true h m hmt)
      refine ⟨hm_false, ?_⟩
      set v' : Vertex 4 := Fin.removeNth m (lowerInit i v hvne).val
      have hv'ne : v' ≠ top4V := by
        intro htop
        have h4 : Cube.weight (lowerInit i v hvne).val = 4 := by
          have hins : (Fin.insertNth m false v' : Vertex 5) = (lowerInit i v hvne).val := by
            rw [← hm_false, Fin.insertNth_self_removeNth]
          rw [← hins, htop, weight_insertNth_false_top]
        have hlt := (lowerInit i v hvne).property
        omega
      have hli : lowerInit m v' hv'ne = lowerInit i v hvne := by
        apply Subtype.ext
        change (Fin.insertNth m false (Fin.removeNth m (lowerInit i v hvne).val) : Vertex 5) = _
        rw [← hm_false, Fin.insertNth_self_removeNth]
      rw [← hli, coeff_lowerA4_lowerInit h m hv'ne] at hcm
      exact hcm
    -- Take the largest d : Fin 4 with i.val ≤ d.val < m.val and ∃ v, hCoeff P v ≠ 0 ∧ v d = true
    let S : Finset (Fin 4) := Finset.univ.filter fun d : Fin 4 ↦
      i.val ≤ d.val ∧ d.val < m.val ∧ ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true
    have hSne : S.Nonempty := by
      obtain ⟨d, hd1, hd2, hv⟩ := hcut
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd1, hd2, hv⟩⟩
    obtain ⟨p, hpS, hpmax⟩ := S.exists_max_image (fun d : Fin 4 ↦ d.val) hSne
    obtain ⟨_, hpi, hpm, v, hv, hvp⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hm_false, hv'⟩ := htransfer v hv
    -- Look at coordinate p.succ : Fin 5 in Fin.insertNth i false v
    have hps_eq : i.succAbove p = p.succ := Fin.succAbove_of_le_castSucc i p (by
      show i.val ≤ p.val; exact hpi)
    have hwp : (Fin.insertNth i false v : Vertex 5) p.succ = true := by
      rw [← hps_eq, Fin.insertNth_apply_succAbove]
      exact hvp
    have hne_m : p.succ ≠ m := by
      intro heq
      rw [heq, hm_false] at hwp
      exact Bool.noConfusion hwp
    have hlt_m : p.val + 1 < m.val := by
      have : p.succ.val ≠ m.val := fun h' ↦ hne_m (Fin.ext h')
      change p.val + 1 ≠ m.val at this
      omega
    let p' : Fin 4 := ⟨p.val + 1, by omega⟩
    have hm_above : m.succAbove p' = p.succ := Fin.succAbove_of_castSucc_lt m p' (by
      show p.val + 1 < m.val; exact hlt_m)
    have hv'p : (Fin.removeNth m (Fin.insertNth i false v : Vertex 5)) p' = true := by
      rw [Fin.removeNth_apply, hm_above]
      exact hwp
    have hp'S : p' ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ p', by show i.val ≤ p.val + 1; omega, hlt_m, _, hv', hv'p⟩
    have hle := hpmax p' hp'S
    change p.val + 1 ≤ p.val at hle
    omega
  constructor
  · intro hdvd
    have hci : (lowerA4 (polyFn P) i).coeff (Finsupp.single (lowerInit i v₀ hv₀ne) 1) ≠ 0 := by
      rw [coeff_lowerA4_lowerInit h i hv₀ne]; exact hv₀
    obtain ⟨μ, hμ⟩ := eq_C_mul_of_dvd_totalDegree_le_one
      (totalDegree_lowerA4_le h i) (totalDegree_lowerA4_le h m) hci hdvd
    have hμ0 : μ ≠ 0 := by
      intro h0; subst h0
      have hcm := congrArg (fun f : 𝓡 ↦ f.coeff (Finsupp.single (lowerInit m v₀ hv₀ne) 1)) hμ
      rw [coeff_lowerA4_lowerInit h m hv₀ne] at hcm
      simp at hcm
      exact hv₀ hcm
    exact hnot_prop μ hμ0 hμ
  · intro hdvd
    have hcm : (lowerA4 (polyFn P) m).coeff (Finsupp.single (lowerInit m v₀ hv₀ne) 1) ≠ 0 := by
      rw [coeff_lowerA4_lowerInit h m hv₀ne]; exact hv₀
    obtain ⟨μ, hμ⟩ := eq_C_mul_of_dvd_totalDegree_le_one
      (totalDegree_lowerA4_le h m) (totalDegree_lowerA4_le h i) hcm hdvd
    have hμ0 : μ ≠ 0 := by
      intro h0; subst h0
      have hci := congrArg (fun f : 𝓡 ↦ f.coeff (Finsupp.single (lowerInit i v₀ hv₀ne) 1)) hμ
      rw [coeff_lowerA4_lowerInit h i hv₀ne] at hci
      simp at hci
      exact hv₀ hci
    have hinv : lowerA4 (polyFn P) m = C μ⁻¹ * lowerA4 (polyFn P) i := by
      rw [hμ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ0, map_one, one_mul]
    exact hnot_prop μ⁻¹ (inv_ne_zero hμ0) hinv

private theorem zeroLayer_r_eq_zero_isolated_k {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0) (hr : ∀ n : Fin 4, rCoeff P n = 0) :
    ∃ (k : Fin 5) (v₀ : Vertex 4),
      hCoeff P v₀ ≠ 0 ∧
      (∀ v : Vertex 4, hCoeff P v ≠ 0 → 1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2) ∧
      (∀ j : Fin 5, j ≠ k → ¬ lowerA4 (polyFn P) k ∣ lowerA4 (polyFn P) j) := by
  classical
  -- Every supported h_v has weight 1 or 2
  have hweight_bounds : ∀ v : Vertex 4, hCoeff P v ≠ 0 → 1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2 := by
    intro v hv
    rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
    · refine ⟨?_, hle⟩
      by_contra h0
      have hw0 : Cube.weight v = 0 := by omega
      rw [(weight_eq_zero_iff v).mp hw0] at hv
      exact hv (hCoeff_bot4V_eq_zero_of_layerA_zero h.isQuadric hA)
    · exact absurd (hr n) hv
    · exact absurd (hCoeff_top4V P) hv
  obtain ⟨v₀, hv₀⟩ : ∃ v : Vertex 4, hCoeff P v ≠ 0 := by
    by_contra hall
    push Not at hall
    apply topSlope_ne_zero_of_fullSupport h.isQuadric h.fullSupport
    rw [topSlope_eq_of_layerA_zero h.isQuadric hA]
    exact Finset.sum_eq_zero fun v _ ↦ by simp [hall v]
  -- Support directions D = {d : Fin 4 | ∃ v, h_v ≠ 0 ∧ v d = true} has size ≥ 2
  let D : Finset (Fin 4) := Finset.univ.filter fun d : Fin 4 ↦
    ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true
  have hD_card : 2 ≤ D.card := by
    by_contra hlt
    have hle1 : D.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hDe : D = ∅ := Finset.card_eq_zero.mp h0
      have hw0 : Cube.weight v₀ = 0 := by
        rw [Cube.weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro d _ htrue
        have hdD : d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ d, v₀, hv₀, htrue⟩
        rw [hDe] at hdD
        exact Finset.notMem_empty d hdD
      have := (hweight_bounds v₀ hv₀).1
      omega
    · obtain ⟨d₀, hd₀⟩ := Finset.card_eq_one.mp h1
      have hall_eq : ∀ v : Vertex 4, hCoeff P v ≠ 0 → v = singleTrue4 d₀ := by
        intro v hv
        have hfalse : ∀ d : Fin 4, d ≠ d₀ → v d = false := by
          intro d hdd
          by_contra ht
          have htrue : v d = true := by cases hvd : v d <;> simp_all
          have hdD : d ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ d, v, hv, htrue⟩
          rw [hd₀, Finset.mem_singleton] at hdD
          exact hdd hdD
        have htrue0 : v d₀ = true := by
          by_contra hf
          have hfd : v d₀ = false := by cases hvd : v d₀ <;> simp_all
          have hbot : v = bot4V := by
            funext d
            by_cases hd : d = d₀
            · subst hd; exact hfd
            · exact hfalse d hd
          rw [hbot] at hv
          exact hv (hCoeff_bot4V_eq_zero_of_layerA_zero h.isQuadric hA)
        funext d
        by_cases hd : d = d₀
        · subst hd; simp [singleTrue4, htrue0]
        · simp [singleTrue4, hd, hfalse d hd]
      have hsum1 := sum_hCoeff_weight_eq_zero_of_layerA_zero h.isQuadric hA 1
      have hsing : hCoeff P (singleTrue4 d₀) = 0 := by
        rw [← hsum1]
        symm
        rw [Finset.sum_eq_single (singleTrue4 d₀)]
        · intro v _ hne
          by_contra hv
          exact hne (hall_eq v hv)
        · intro hnot
          exfalso
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singleTrue4 d₀⟩)
      rw [hall_eq v₀ hv₀] at hv₀
      exact hv₀ hsing
  -- Pick singleton proportionality class k ∈ {0, 2, 4}
  obtain ⟨k, hk_iso⟩ : ∃ k : Fin 5, ∀ j : Fin 5, j ≠ k → ¬ lowerA4 (polyFn P) k ∣ lowerA4 (polyFn P) j := by
    by_cases h0D : (0 : Fin 4) ∈ D
    · refine ⟨0, fun j hj ↦ ?_⟩
      have h0lt : (0 : Fin 5) < j := Fin.pos_iff_ne_zero.mpr hj
      have hcut : ∃ d : Fin 4, (0 : Fin 5).val ≤ d.val ∧ d.val < j.val ∧
          ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true :=
        ⟨0, by simp, h0lt, (Finset.mem_filter.mp h0D).2⟩
      exact (not_dvd_lowerA4_of_cut h.isQuadric hA ⟨v₀, hv₀⟩ h0lt hcut).1
    · by_cases h3D : (3 : Fin 4) ∈ D
      · refine ⟨4, fun j hj ↦ ?_⟩
        have hjlt : j < (4 : Fin 5) := lt_of_le_of_ne (Fin.le_last j) hj
        have hcut : ∃ d : Fin 4, j.val ≤ d.val ∧ d.val < (4 : Fin 5).val ∧
            ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true :=
          ⟨3, by omega, by decide, (Finset.mem_filter.mp h3D).2⟩
        exact (not_dvd_lowerA4_of_cut h.isQuadric hA ⟨v₀, hv₀⟩ hjlt hcut).2
      · -- Since D ⊆ {1, 2} and D.card ≥ 2, we have 1 ∈ D and 2 ∈ D!
        have hDsub : D ⊆ ({1, 2} : Finset (Fin 4)) := by
          intro d hd
          fin_cases d
          · exact absurd hd h0D
          · simp
          · simp
          · exact absurd hd h3D
        have hDeq : D = ({1, 2} : Finset (Fin 4)) :=
          Finset.eq_of_subset_of_card_le hDsub (by
            have hc2 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
            omega)
        have h1D : (1 : Fin 4) ∈ D := by rw [hDeq]; simp
        have h2D : (2 : Fin 4) ∈ D := by rw [hDeq]; simp
        refine ⟨2, fun j hj ↦ ?_⟩
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hcut : ∃ d : Fin 4, j.val ≤ d.val ∧ d.val < (2 : Fin 5).val ∧
              ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true :=
            ⟨1, by show j.val ≤ 1; have : j.val < 2 := hlt; omega,
              by decide, (Finset.mem_filter.mp h1D).2⟩
          exact (not_dvd_lowerA4_of_cut h.isQuadric hA ⟨v₀, hv₀⟩ hlt hcut).2
        · have hcut : ∃ d : Fin 4, (2 : Fin 5).val ≤ d.val ∧ d.val < j.val ∧
              ∃ v : Vertex 4, hCoeff P v ≠ 0 ∧ v d = true :=
            ⟨2, by decide, by show 2 < j.val; have : 2 < j.val := hgt; omega,
              (Finset.mem_filter.mp h2D).2⟩
          exact (not_dvd_lowerA4_of_cut h.isQuadric hA ⟨v₀, hv₀⟩ hgt hcut).1
  exact ⟨k, v₀, hv₀, hweight_bounds, hk_iso⟩

private theorem zeroLayer_r_eq_zero_not_dvd_U {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hA : layerA P = 0) {v₀ : Vertex 4} (hv₀ : hCoeff P v₀ ≠ 0)
    (hweight_bounds : ∀ v : Vertex 4, hCoeff P v ≠ 0 → 1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2)
    (k : Fin 5) :
    ¬ lowerA4 (polyFn P) k ∣ upperRawSlope P k := by
  classical
  let suppH : Finset (Vertex 4) := Finset.univ.filter fun v : Vertex 4 ↦ hCoeff P v ≠ 0
  have hSne : suppH.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
  obtain ⟨vmax, hvmaxS, hvmax⟩ := suppH.exists_max_image (fun v : Vertex 4 ↦ Cube.weight v) hSne
  have hvmax_ne : hCoeff P vmax ≠ 0 := (Finset.mem_filter.mp hvmaxS).2
  have hvmax_le : Cube.weight vmax ≤ 2 := (hweight_bounds vmax hvmax_ne).2
  have hv₀ne : v₀ ≠ top4V := fun heq ↦ hv₀ (by rw [heq, hCoeff_top4V])
  have hck : (lowerA4 (polyFn P) k).coeff (Finsupp.single (lowerInit k v₀ hv₀ne) 1) ≠ 0 := by
    rw [coeff_lowerA4_lowerInit h k hv₀ne]; exact hv₀
  have hdegU : (upperRawSlope P k).totalDegree ≤ 1 := by
    rw [upperRawSlope, topSlope_eq_of_layerA_zero h hA, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec]
    split_ifs
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
    · simp
  intro hdvd
  obtain ⟨μ, hμ⟩ := eq_C_mul_of_dvd_totalDegree_le_one
    (totalDegree_lowerA4_le h k) hdegU hck hdvd
  let wstar : InitialVertex 4 := upperInit k vmax hvmax_le
  have hwstar_U : (upperRawSlope P k).coeff (Finsupp.single wstar 1) = hCoeff P vmax := by
    rw [upperRawSlope, topSlope_eq_of_layerA_zero h hA, map_sum, coeff_sum]
    rw [Finset.sum_eq_single vmax]
    · rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left hvmax_le]
      simp [coeff_C_mul, coeff_X, wstar]
    · intro v _ hvne
      rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec]
      split_ifs with hvle
      · have hne : upperInit k v hvle ≠ wstar := fun heq ↦ hvne (upperInit_injective k _ _ heq)
        have hne' : Finsupp.single (upperInit k v hvle) (1 : ℕ) ≠ Finsupp.single wstar 1 := fun heq ↦ by
          have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f wstar) heq
          simp [hne.symm] at this
        simp [coeff_C_mul, coeff_X, hne']
      · simp
    · intro hm; exact absurd (Finset.mem_univ vmax) hm
  have hwstar_L : (lowerA4 (polyFn P) k).coeff (Finsupp.single wstar 1) = 0 := by
    rw [lowerA4_eq_sum_of_layerA_zero h hA k, coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · simp
    · by_cases hcv : hCoeff P v = 0
      · simp [hcv]
      · have hle : Cube.weight v ≤ Cube.weight vmax :=
          hvmax v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv⟩)
        have hne : lowerInit k v hv ≠ wstar := by
          intro heq
          have hw := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.val) heq
          rw [weight_lowerInit, weight_upperInit] at hw
          omega
        have hne' : Finsupp.single (lowerInit k v hv) (1 : ℕ) ≠ Finsupp.single wstar 1 := fun heq ↦ by
          have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f wstar) heq
          simp [hne.symm] at this
        simp [coeff_C_mul, coeff_X, hne']
  have hc := congrArg (fun f : 𝓡 ↦ f.coeff (Finsupp.single wstar 1)) hμ
  rw [hwstar_U, coeff_C_mul, hwstar_L, mul_zero] at hc
  exact hvmax_ne hc

private theorem zeroLayer_r_eq_zero_elim_rel {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    {k i : Fin 5} (hik : i ≠ k) {y : InitialVertex 4}
    (hφk_Lk : elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y) (lowerA4 (polyFn P) k) = 0)
    (hφk_Mk : elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y) (lowerB4 (polyFn P) k) ≠ 0)
    (hφk_Bi : elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y) (upperB4 (polyFn P) i) = 0) :
    let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
      (restPoly (lowerA4 (polyFn P) k) y)
    φk (upperC P i k) * (∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) =
    ∑ j ∈ (Finset.univ.erase i).erase k,
      C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
        ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := by
  classical
  dsimp only
  set φk : 𝓡 →+* MvPolynomial {w : InitialVertex 4 // w ≠ y} K :=
    elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1)) (restPoly (lowerA4 (polyFn P) k) y)
  have hBi := congrArg φk (upperB4_eq_quadric h hLne i)
  rw [hφk_Bi, map_add, map_sub, map_mul, map_prod, map_sum, map_sum] at hBi
  have hprod_i : (∏ l ∈ Finset.univ.erase i, φk (lowerA4 (polyFn P) l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) hφk_Lk
  rw [hprod_i, mul_zero, zero_sub] at hBi
  have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
  have hsingle : (∑ j ∈ Finset.univ.erase i,
      φk (upperC P i j * lowerB4 (polyFn P) j * ∏ l ∈ (Finset.univ.erase i).erase j, lowerA4 (polyFn P) l)) =
      φk (lowerB4 (polyFn P) k) * (φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) := by
    rw [Finset.sum_eq_single k]
    · simp only [map_mul, map_prod]; ring
    · intro j hj hjk
      simp only [map_mul, map_prod]
      have hk2 : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨hjk.symm, hk_mem⟩
      rw [Finset.prod_eq_zero hk2 hφk_Lk, mul_zero]
    · intro hk'; exact absurd hk_mem hk'
  have hdouble : (∑ j ∈ Finset.univ.erase i, φk (∑ m ∈ Finset.univ.erase i,
      if j < m then C (sCoeff P (dIdx i j) (dIdx i m)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) m *
        ∏ l ∈ ((Finset.univ.erase i).erase j).erase m, lowerA4 (polyFn P) l else 0)) =
      φk (lowerB4 (polyFn P) k) *
        ∑ j ∈ (Finset.univ.erase i).erase k,
          C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
            ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := by
    have hinner : ∀ j ∈ Finset.univ.erase i,
        φk (∑ m ∈ Finset.univ.erase i,
          if j < m then C (sCoeff P (dIdx i j) (dIdx i m)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) m *
            ∏ l ∈ ((Finset.univ.erase i).erase j).erase m, lowerA4 (polyFn P) l else 0) =
        if j = k then
          φk (lowerB4 (polyFn P) k) *
            ∑ m ∈ (Finset.univ.erase i).erase k,
              if k < m then C (sCoeff P (dIdx i k) (dIdx i m)) * φk (lowerB4 (polyFn P) m) *
                ∏ l ∈ ((Finset.univ.erase i).erase k).erase m, φk (lowerA4 (polyFn P) l) else 0
        else if j < k then
          φk (lowerB4 (polyFn P) k) *
            (C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
              ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l))
        else 0 := by
      intro j hj
      rw [map_sum]
      by_cases hjk : j = k
      · subst j
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.mul_sum]
        rw [← Finset.add_sum_erase _ _ hk_mem,
          ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl k), map_zero, zero_add]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs
        · simp only [map_mul, map_prod, φk, elimVarHom_C]; ring
        · simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
        rw [Finset.sum_eq_single k]
        · by_cases hlt : j < k
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
            simp only [map_mul, map_prod, φk, elimVarHom_C]
            rw [sCoeff_symm P (dIdx i j) (dIdx i k), Finset.erase_right_comm]
            ring
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hlt, map_zero]
        · intro m _ hmk
          split_ifs
          · simp only [map_mul, map_prod]
            have hk3 : k ∈ ((Finset.univ.erase i).erase j).erase m :=
              Finset.mem_erase.mpr ⟨Ne.symm hmk, Finset.mem_erase.mpr ⟨Ne.symm hjk, hk_mem⟩⟩
            rw [Finset.prod_eq_zero hk3 hφk_Lk, mul_zero]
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
      have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxk]
      split_ifs <;> simp
    rw [hrest, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
    rcases lt_or_gt_of_ne hxk with hlt | hgt
    · have hnot : ¬ k < x := not_lt.mpr (le_of_lt hlt)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hlt h, zero_add]
    · have hnot : ¬ x < k := not_lt.mpr (le_of_lt hgt)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
  rw [hsingle, hdouble] at hBi
  have hfac : φk (lowerB4 (polyFn P) k) *
      (-(φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) +
        ∑ j ∈ (Finset.univ.erase i).erase k,
          C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
            ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l)) = 0 := by
    linear_combination -hBi
  have hzero := (mul_eq_zero.mp hfac).resolve_left hφk_Mk
  linear_combination -hzero

private theorem zeroLayer_r_eq_zero_setup {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0) (hr : ∀ n : Fin 4, rCoeff P n = 0) :
    ∃ (k i : Fin 5) (y : InitialVertex 4),
      i ≠ k ∧ Cube.weight y.val ≤ 2 ∧ y.val i = false ∧
      (∀ v : Vertex 4, hCoeff P v ≠ 0 → 1 ≤ Cube.weight v ∧ Cube.weight v ≤ 2) ∧
      (∀ j : Fin 5, j ≠ k → ¬ lowerA4 (polyFn P) k ∣ lowerA4 (polyFn P) j) ∧
      (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0 ∧
      let φk := elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))
        (restPoly (lowerA4 (polyFn P) k) y)
      φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l) =
        ∑ j ∈ (Finset.univ.erase i).erase k,
          C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
            ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) := by
  classical
  have hQ := multiAffine4_polyFn h.multiAffine
  have hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0 := lowerA4_ne_zero_of_consistent5 hQ h.consistent
  obtain ⟨k, v₀, hv₀, hweight_bounds, hk_iso⟩ := zeroLayer_r_eq_zero_isolated_k h hA hr
  have hnot_dvd_U : ¬ lowerA4 (polyFn P) k ∣ upperRawSlope P k :=
    zeroLayer_r_eq_zero_not_dvd_U h.isQuadric hA hv₀ hweight_bounds k
  have hv₀_le : Cube.weight v₀ ≤ 2 := (hweight_bounds v₀ hv₀).2
  have hv₀ne : v₀ ≠ top4V := (weight_le_two_iff v₀).mp hv₀_le |>.1
  obtain ⟨y, hy_eq⟩ : ∃ y : InitialVertex 4, y = lowerInit k v₀ hv₀ne := ⟨lowerInit k v₀ hv₀ne, rfl⟩
  have hy_wt : Cube.weight y.val ≤ 2 := by rw [hy_eq, weight_lowerInit]; exact hv₀_le
  have hcy : (lowerA4 (polyFn P) k).coeff (Finsupp.single y 1) ≠ 0 := by
    rw [hy_eq, coeff_lowerA4_lowerInit h.isQuadric k hv₀ne]; exact hv₀
  let φk : 𝓡 →+* MvPolynomial {w : InitialVertex 4 // w ≠ y} K :=
    elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1)) (restPoly (lowerA4 (polyFn P) k) y)
  have hφk_zero (f : 𝓡) : φk f = 0 ↔ lowerA4 (polyFn P) k ∣ f :=
    elimVarHom_eq_zero_iff (totalDegree_lowerA4_le h.isQuadric k) hcy f
  have hφk_Lk : φk (lowerA4 (polyFn P) k) = 0 := (hφk_zero _).mpr dvd_rfl
  have hφk_Mk : φk (lowerB4 (polyFn P) k) ≠ 0 :=
    mt (hφk_zero _).mp (not_dvd_lowerB4_of_irreducible h hA k)
  have hφk_Lj : ∀ j : Fin 5, j ≠ k → φk (lowerA4 (polyFn P) j) ≠ 0 := fun j hjk ↦
    mt (hφk_zero _).mp (hk_iso j hjk)
  have hφk_Uk : φk (upperRawSlope P k) ≠ 0 := mt (hφk_zero _).mp hnot_dvd_U
  have hupperA_simp (i : Fin 5) :
      upperA4 (polyFn P) i = upperRawSlope P i * ∏ l ∈ Finset.univ.erase i, lowerA4 (polyFn P) l := by
    rw [upperA4_eq_quadric h.isQuadric hLne i]
    have h0 : (∑ j ∈ Finset.univ.erase i,
        C (rCoeff P (dIdx i j)) * lowerB4 (polyFn P) j *
          ∏ l ∈ (Finset.univ.erase i).erase j, lowerA4 (polyFn P) l) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [hr]
    rw [h0, sub_zero]
  obtain ⟨i, hik, hyi⟩ : ∃ i : Fin 5, i ≠ k ∧ y.val i = false := by
    have hcard_false : 3 ≤ (Finset.univ.filter fun m : Fin 5 ↦ y.val m = false).card := by
      have hcompl : (Finset.univ.filter fun m : Fin 5 ↦ y.val m = false) =
          (Finset.univ.filter fun m : Fin 5 ↦ y.val m = true)ᶜ := by
        ext m; simp
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
      change 3 ≤ 5 - Cube.weight y.val
      omega
    have hcard_erase : 2 ≤ ((Finset.univ.filter fun m : Fin 5 ↦ y.val m = false).erase k).card := by
      by_cases hkmem : k ∈ Finset.univ.filter fun m : Fin 5 ↦ y.val m = false
      · rw [Finset.card_erase_of_mem hkmem]; omega
      · rw [Finset.erase_eq_of_notMem hkmem]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.filter fun m : Fin 5 ↦ y.val m = false).erase k).card)
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    exact ⟨i, hne, (Finset.mem_filter.mp hm).2⟩
  have hφk_Bi : φk (upperB4 (polyFn P) i) = 0 := by
    have hcr := crossPoly4_eq_zero_of_consistent5 hQ h.consistent i k
    rw [crossPoly4, sub_eq_zero] at hcr
    have hφ := congrArg φk hcr
    rw [map_mul, map_mul, hupperA_simp k, hupperA_simp i, map_mul, map_mul, map_prod, map_prod] at hφ
    have hAi0 : (∏ l ∈ Finset.univ.erase i, φk (lowerA4 (polyFn P) l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩) hφk_Lk
    rw [hAi0, mul_zero, mul_zero] at hφ
    have hAk_ne : φk (upperRawSlope P k) * ∏ l ∈ Finset.univ.erase k, φk (lowerA4 (polyFn P) l) ≠ 0 :=
      mul_ne_zero hφk_Uk (Finset.prod_ne_zero_iff.mpr fun l hl ↦ hφk_Lj l (Finset.mem_erase.mp hl).1)
    exact (mul_eq_zero.mp hφ).resolve_right hAk_ne
  exact ⟨k, i, y, hik, hy_wt, hyi, hweight_bounds, hk_iso, hcy,
    zeroLayer_r_eq_zero_elim_rel h.isQuadric hLne hik hφk_Lk hφk_Mk hφk_Bi⟩

/-- **Z0 exclusion**: over any infinite field `K`, an irreducible, full-support, consistent
multiaffine quadric `P` cannot have `layerA P = 0` and `∀ n, rCoeff P n = 0`. -/
theorem zeroLayer_r_eq_zero_false {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hA : layerA P = 0) (hr : ∀ n : Fin 4, rCoeff P n = 0) : False := by
  classical
  obtain ⟨k, i, y, hik, hy_wt, hyi, hweight_bounds, hk_iso, hcy, hrel_R'⟩ :=
    zeroLayer_r_eq_zero_setup h hA hr
  dsimp only at hrel_R'
  let φk : 𝓡 →+* MvPolynomial {w : InitialVertex 4 // w ≠ y} K :=
    elimVarHom y ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1)) (restPoly (lowerA4 (polyFn P) k) y)
  change φk (upperC P i k) * ∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l) =
      ∑ j ∈ (Finset.univ.erase i).erase k,
        C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
          ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l) at hrel_R'
  have hφk_zero (f : 𝓡) : φk f = 0 ↔ lowerA4 (polyFn P) k ∣ f :=
    elimVarHom_eq_zero_iff (totalDegree_lowerA4_le h.isQuadric k) hcy f
  have hφk_Lj : ∀ j : Fin 5, j ≠ k → φk (lowerA4 (polyFn P) j) ≠ 0 := fun j hjk ↦
    mt (hφk_zero _).mp (hk_iso j hjk)
  -- Specialize low variables of R' to a point where ∏_{l ≠ k} φk (L_l) ≠ 0, keeping the 10 triple variables formal!
  have hL_vars_low : ∀ l : Fin 5, ∀ w ∈ (φk (lowerA4 (polyFn P) l)).vars, Cube.weight w.val.val ≤ 2 := by
    intro l w hw
    -- Every variable in lowerA4 l has weight ≤ 2 (since r = 0), and restPoly (L_k) y has weight ≤ 2!
    have hsupp_low : ∀ (G : 𝓡), (∀ u ∈ G.vars, Cube.weight u.val ≤ 2) →
        ∀ z ∈ (φk G).vars, Cube.weight z.val.val ≤ 2 := by
      intro G hG
      -- Check by induction on G? Better: via vars of restPoly (L_k) y!
      have hrest_low : ∀ z ∈ (restPoly (lowerA4 (polyFn P) k) y).vars, Cube.weight z.val.val ≤ 2 := by
        intro z hz
        have hLk_low : ∀ u ∈ (lowerA4 (polyFn P) k).vars, Cube.weight u.val ≤ 2 := by
          intro u hu
          rw [lowerA4_eq_sum_of_layerA_zero h.isQuadric hA k] at hu
          obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hu)
          split_ifs at hv with hvt
          · simp at hv
          · by_cases hcv : hCoeff P v = 0
            · simp [hcv] at hv
            · have h2 := vars_mul _ _ hv
              rw [vars_C, Finset.empty_union, vars_X] at h2
              have heq := Finset.mem_singleton.mp h2
              rw [heq, weight_lowerInit]
              exact (hweight_bounds v hcv).2
        have hmem : z.val ∈ (lowerA4 (polyFn P) k).vars := by
          have hz' : z.val ∈ (rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y)).vars :=
            mem_vars_rename_of_injective Subtype.val_injective hz
          have hren : rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y) =
              aeval (update (X : InitialVertex 4 → 𝓡) y 0) (lowerA4 (polyFn P) k) := by
            clear hz hz' hLk_low hG
            generalize lowerA4 (polyFn P) k = L
            induction L using MvPolynomial.induction_on with
            | C a => simp [restPoly]
            | add p q hp hq => rw [restPoly, map_add, map_add, map_add]; exact congrArg₂ (· + ·) hp hq
            | mul_X p u ih =>
              rw [restPoly, map_mul, map_mul, map_mul]; refine congrArg₂ (· * ·) ih ?_
              simp only [aeval_X]
              by_cases hu : u = y
              · subst hu; simp
              · simp [hu]
          rw [hren] at hz'
          have hsub := CubeType.vars_aeval_update_subset y (0 : 𝓡) (lowerA4 (polyFn P) k) hz'
          simp only [vars_0, Finset.union_empty] at hsub
          exact Finset.mem_of_mem_erase hsub
        exact hLk_low z.val hmem
      intro z hz
      have hφ_sub : (φk G).vars ⊆
          G.vars.biUnion fun u ↦ (if h : u = y then -C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹ *
            restPoly (lowerA4 (polyFn P) k) y else X ⟨u, h⟩).vars :=
        vars_aeval_subset' _ G
      obtain ⟨u, huG, hzu⟩ := Finset.mem_biUnion.mp (hφ_sub hz)
      split_ifs at hzu with huy
      · have h1 := vars_mul _ _ hzu
        rw [vars_neg, vars_C, Finset.empty_union] at h1
        exact hrest_low z h1
      · rw [vars_X] at hzu
        have heq := Finset.mem_singleton.mp hzu
        rw [heq]
        exact hG u huG
    apply hsupp_low (lowerA4 (polyFn P) l) _ w hw
    intro u hu
    rw [lowerA4_eq_sum_of_layerA_zero h.isQuadric hA l] at hu
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hu)
    split_ifs at hv with hvt
    · simp at hv
    · by_cases hcv : hCoeff P v = 0
      · simp [hcv] at hv
      · have h2 := vars_mul _ _ hv
        rw [vars_C, Finset.empty_union, vars_X] at h2
        have heq := Finset.mem_singleton.mp h2
        rw [heq, weight_lowerInit]
        exact (hweight_bounds v hcv).2
  -- Pick a point a_all : {w // w ≠ y} → K where ∏_{l ≠ k} φk (L_l) ≠ 0
  have hprod_R' : (∏ l ∈ Finset.univ.erase k, φk (lowerA4 (polyFn P) l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l hl ↦ hφk_Lj l (Finset.mem_erase.mp hl).1
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_R'
  rw [map_prod, Finset.prod_ne_zero_iff] at ha₀
  -- Define specialization ψ : R' →+* MvPolynomial {w : InitialVertex 4 // Cube.weight w.val = 3} K
  -- sending weight ≤ 2 vars to C (a₀ w), weight 3 vars to X ⟨w.val, _⟩!
  let Triple := {w : InitialVertex 4 // Cube.weight w.val = 3}
  let ψ : MvPolynomial {w : InitialVertex 4 // w ≠ y} K →+* MvPolynomial Triple K :=
    (aeval (fun w : {w : InitialVertex 4 // w ≠ y} ↦
      if hw : Cube.weight w.val.val = 3 then (X ⟨w.val, hw⟩ : MvPolynomial Triple K) else C (a₀ w))).toRingHom
  -- For any l ≠ k, ψ (φk (L_l)) = C (eval a₀ (φk (L_l)))
  have hψ_L (l : Fin 5) : ψ (φk (lowerA4 (polyFn P) l)) = C (MvPolynomial.eval a₀ (φk (lowerA4 (polyFn P) l))) := by
    let p := φk (lowerA4 (polyFn P) l)
    have hlow : ∀ w ∈ p.vars, Cube.weight w.val.val ≤ 2 := hL_vars_low l
    have h1 : ψ p = eval₂ C (fun w ↦ C (a₀ w)) p := by
      refine MvPolynomial.eval₂_congr (p := p) (f := C) _ _ fun {w} {c} hw hc ↦ ?_
      have hle := hlow w ((mem_vars_iff_mem_support w).mpr ⟨c, mem_support_iff.mpr hc, hw⟩)
      have hne3 : Cube.weight w.val.val ≠ 3 := by omega
      simp [hne3]
    rw [h1]
    have h2 : eval₂ (C (σ := Triple)) (fun w ↦ C (a₀ w)) p = C (MvPolynomial.eval a₀ p) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
      | mul_X p₁ w ih => simp [map_mul, ih]
    exact h2
  -- Show totalDegree (ψ (φk (upperC P i k))) ≤ 1
  have hψ_C_deg : (ψ (φk (upperC P i k))).totalDegree ≤ 1 := by
    have hrest_deg : (restPoly (lowerA4 (polyFn P) k) y).totalDegree ≤ 1 := by
      rw [restPoly, lowerA4_eq_sum_of_layerA_zero h.isQuadric hA k, map_sum]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
      split_ifs
      · simp
      · rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
        split_ifs
        · simp
        · exact (totalDegree_C_mul_le _ _).trans (by simp)
    have hψ_φ_X (u : InitialVertex 4) : (ψ (φk (X u))).totalDegree ≤ 1 := by
      by_cases huy : u = y
      · subst u
        rw [show φk (X y) = -C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹ *
            restPoly (lowerA4 (polyFn P) k) y from elimVarHom_X_self y _ _]
        rw [map_mul, map_neg, show ψ (C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹) =
            C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹ from by simp [ψ]]
        -- restPoly has only low variables, so ψ sends it to a constant!
        have hψ_rest : (ψ (restPoly (lowerA4 (polyFn P) k) y)).totalDegree ≤ 1 := by
          rw [restPoly, lowerA4_eq_sum_of_layerA_zero h.isQuadric hA k, map_sum, map_sum]
          refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
          split_ifs
          · simp
          · rw [map_mul, aeval_C, algebraMap_eq, aeval_X]
            split_ifs
            · simp
            · rw [map_mul]
              have hψC : ψ (C (hCoeff P v)) = C (hCoeff P v) := aeval_C _ _
              rw [hψC]
              refine (totalDegree_C_mul_le _ _).trans ?_
              dsimp only [ψ]
              rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
              split_ifs <;> simp
        calc (-C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹ *
                ψ (restPoly (lowerA4 (polyFn P) k) y)).totalDegree
            = (C (-((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹) *
                ψ (restPoly (lowerA4 (polyFn P) k) y)).totalDegree := by rw [map_neg]
          _ ≤ (ψ (restPoly (lowerA4 (polyFn P) k) y)).totalDegree := totalDegree_C_mul_le _ _
          _ ≤ 1 := hψ_rest
      · rw [show φk (X u) = X ⟨u, huy⟩ from elimVarHom_X_ne y _ _ huy]
        simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
        split_ifs <;> simp
    rw [upperC, tripleLin, map_add, aeval_C, algebraMap_eq, map_sum, map_add, map_sum, map_add, map_sum]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [show φk (C _) = C _ from elimVarHom_C _ _ _ _, show ψ (C _) = C _ from aeval_C _ _]; simp
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v hv ↦ ?_)
      rw [map_mul, aeval_C, algebraMap_eq, aeval_X, upperInitVec, dite_eq_left (mem_lowVerts.mp hv),
        map_mul, map_mul, show φk (C _) = C _ from elimVarHom_C _ _ _ _,
        show ψ (C _) = C _ from aeval_C _ _]
      exact (totalDegree_C_mul_le _ _).trans (hψ_φ_X _)
  -- Helper: compute the coefficient of a degree-2 triple monomial in ψ (φk (lowerB4 j))
  have hψ_M_coeff (j : Fin 5) {p q : Fin 5} (hpj : p ≠ j) (hqj : q ≠ j) (hpq : p < q) :
      ∀ (j' : Fin 5),
        let mp : Triple := ⟨missPair j p hpj.symm, weight_missPair hpj.symm⟩
        let mq : Triple := ⟨missPair j q hqj.symm, weight_missPair hqj.symm⟩
        (ψ (φk (lowerB4 (polyFn P) j'))).coeff (Finsupp.single mp 1 + Finsupp.single mq 1) =
          if j' = j then sCoeff P (dIdx j p) (dIdx j q) else 0 := by
    intro j' mp mq
    -- Expand lowerB4 j' = aeval (lowerVec4 0 j') (topFree P) via topFree_eq_split!
    -- Under ψ ∘ φk ∘ aeval (lowerVec4 0 j'):
    --   - any low vertex v (weight ≤ 2) goes to lowerInit j' v (weight ≤ 2), so φk stays weight ≤ 2, so ψ is a CONSTANT C (...)!
    --   - any triple vertex lagW3 n goes to missPair j' (j'.succAbove n) (weight 3, ≠ y), so ψ ∘ φk sends it to X ⟨missPair ..., _⟩!
    have hlow_const (u : InitialVertex 4) (hu : Cube.weight u.val ≤ 2) :
        ∃ c : K, ψ (φk (X u)) = C c := by
      by_cases huy : u = y
      · subst u
        -- φk (X y) = -C c⁻¹ * restPoly L_k y has only weight ≤ 2 vars!
        have hvars : ∀ w ∈ (φk (X y)).vars, Cube.weight w.val.val ≤ 2 := by
          intro w hw
          have h1 : φk (X y) = -C ((lowerA4 (polyFn P) k).coeff (Finsupp.single y 1))⁻¹ *
              restPoly (lowerA4 (polyFn P) k) y := elimVarHom_X_self y _ _
          rw [h1] at hw
          have h2 := vars_mul _ _ hw
          rw [vars_neg, vars_C, Finset.empty_union] at h2
          -- every var in restPoly L_k y is in (lowerA4 k).vars
          have hren : rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y) =
              aeval (update (X : InitialVertex 4 → 𝓡) y 0) (lowerA4 (polyFn P) k) := by
            clear h1 h2 hw
            generalize lowerA4 (polyFn P) k = L
            induction L using MvPolynomial.induction_on with
            | C a => simp [restPoly]
            | add a b ha hb => rw [restPoly, map_add, map_add, map_add]; exact congrArg₂ (· + ·) ha hb
            | mul_X a v ih =>
              rw [restPoly, map_mul, map_mul, map_mul]; refine congrArg₂ (· * ·) ih ?_
              simp only [aeval_X]
              by_cases hv : v = y
              · subst hv; simp
              · simp [hv]
          have hw' : w.val ∈ (rename Subtype.val (restPoly (lowerA4 (polyFn P) k) y)).vars :=
            mem_vars_rename_of_injective Subtype.val_injective h2
          rw [hren] at hw'
          have hmemL := Finset.mem_of_mem_erase
            (by simpa [vars_0] using CubeType.vars_aeval_update_subset y (0 : 𝓡) (lowerA4 (polyFn P) k) hw')
          rw [lowerA4_eq_sum_of_layerA_zero h.isQuadric hA k] at hmemL
          obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hmemL)
          split_ifs at hv with hvt
          · simp at hv
          · by_cases hcv : hCoeff P v = 0
            · simp [hcv] at hv
            · have hm := vars_mul _ _ hv
              rw [vars_C, Finset.empty_union, vars_X] at hm
              rw [Finset.mem_singleton.mp hm, weight_lowerInit]
              exact (hweight_bounds v hcv).2
        refine ⟨MvPolynomial.eval a₀ (φk (X y)), ?_⟩
        have hcongr : ψ (φk (X y)) = eval₂ C (fun w ↦ C (a₀ w)) (φk (X y)) := by
          refine MvPolynomial.eval₂_congr (p := φk (X y)) (f := C) _ _ fun {w} {c} hw hc ↦ ?_
          have hle := hvars w ((mem_vars_iff_mem_support w).mpr ⟨c, mem_support_iff.mpr hc, hw⟩)
          have hne3 : Cube.weight w.val.val ≠ 3 := by omega
          simp [hne3]
        rw [hcongr]
        generalize φk (X y) = g
        induction g using MvPolynomial.induction_on with
        | C a => simp
        | add p₁ p₂ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X p₁ w ih => simp [map_mul, ih]
      · refine ⟨a₀ ⟨u, huy⟩, ?_⟩
        rw [show φk (X u) = X ⟨u, huy⟩ from elimVarHom_X_ne y _ _ huy]
        have hne3 : Cube.weight u.val ≠ 3 := by omega
        simp [ψ, hne3]
    have hlow_eval_const (F : MvPolynomial (Vertex 4) K) (hF : ∀ v ∈ F.vars, Cube.weight v ≤ 2) :
        ∃ c : K, ψ (φk (aeval (lowerVec4 0 j') F)) = C c := by
      have hdeg0 : (ψ (φk (aeval (lowerVec4 0 j') F))).vars = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        have hcomp : ψ (φk (aeval (lowerVec4 0 j') F)) =
            aeval (fun v : Vertex 4 ↦ ψ (φk (lowerVec4 0 j' v))) F := by
          clear hF ht
          induction F using MvPolynomial.induction_on with
          | C a =>
            rw [aeval_C, algebraMap_eq, show φk (C a) = C a from elimVarHom_C _ _ _ _,
              show ψ (C a) = C a from aeval_C _ _, aeval_C, algebraMap_eq]
          | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
          | mul_X a v ih => rw [map_mul, map_mul, map_mul, map_mul, ih, aeval_X, aeval_X]
        rw [hcomp] at ht
        obtain ⟨v, hvF, htv⟩ := Finset.mem_biUnion.mp (vars_aeval_subset' _ F ht)
        have hvle := hF v hvF
        have hvne : v ≠ top4V := (weight_le_two_iff v).mp hvle |>.1
        have hlv : lowerVec4 0 j' v = (X (lowerInit j' v hvne) : 𝓡) := by
          simp [lowerVec4, lower4_of_ne_top j' hvne, lowerInit]
        rw [hlv] at htv
        obtain ⟨c, hc⟩ := hlow_const (lowerInit j' v hvne) (by rw [weight_lowerInit]; exact hvle)
        rw [hc, vars_C] at htv
        exact Finset.notMem_empty t htv
      refine ⟨(ψ (φk (aeval (lowerVec4 0 j') F))).coeff 0, ?_⟩
      ext d
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd0]
        by_contra hc
        obtain ⟨t, ht⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
        have htmem : t ∈ (ψ (φk (aeval (lowerVec4 0 j') F))).vars :=
          (mem_vars_iff_mem_support t).mpr ⟨d, mem_support_iff.mpr hc, ht⟩
        rw [hdeg0] at htmem
        exact Finset.notMem_empty t htmem
    have htriple_X (n : Fin 4) :
        ψ (φk (aeval (lowerVec4 (0 : 𝓡) j') (X (lagW3 n) : MvPolynomial (Vertex 4) K))) =
          X ⟨missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm,
            weight_missPair (Fin.succAbove_ne j' n).symm⟩ := by
      rw [aeval_X]
      have hlv : lowerVec4 (0 : 𝓡) j' (lagW3 n) =
          (X (missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm) : 𝓡) := by
        rw [← lowerInit_lagW3_succAbove j' n]
        simp [lowerVec4, lower4_of_ne_top j' (lagW3_ne_top4V n), lowerInit]
      rw [hlv]
      have hney : missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm ≠ y := by
        intro heq
        have hw := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.val) heq
        rw [weight_missPair] at hw
        omega
      rw [show φk (X _) = X ⟨_, hney⟩ from elimVarHom_X_ne y _ _ hney]
      simp [ψ, weight_missPair]
    rw [lowerB4_eq_aeval h.isQuadric j', topFree_eq_split h.isQuadric]
    simp only [map_add, map_sum, map_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    have hlow_vars : ∀ v ∈ (lowPart P).vars, Cube.weight v ≤ 2 := by
      intro v hv
      obtain ⟨w, _, hvw⟩ := Finset.mem_biUnion.mp (vars_aeval_subset' _ P hv)
      split_ifs at hvw with hw
      · rw [vars_X, Finset.mem_singleton] at hvw; rwa [hvw]
      · simp at hvw
    have htl_vars (n : Fin 4) : ∀ v ∈ (tripleLin P n).vars, Cube.weight v ≤ 2 := by
      intro v hv
      rw [tripleLin] at hv
      have h1 := vars_add_subset _ _ hv
      rw [vars_C, Finset.empty_union] at h1
      obtain ⟨w, hw, hvw⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h1)
      have h2 := vars_mul _ _ hvw
      rw [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at h2
      rw [h2]; exact mem_lowVerts.mp hw
    obtain ⟨cD, hcD⟩ := hlow_eval_const (lowPart P) hlow_vars
    have hd_deg2 : (Finsupp.single mp (1 : ℕ) + Finsupp.single mq 1).sum (fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    have hcD0 : (C cD : MvPolynomial Triple K).coeff (Finsupp.single mp 1 + Finsupp.single mq 1) = 0 := by
      have hne : (0 : Triple →₀ ℕ) ≠ Finsupp.single mp 1 + Finsupp.single mq 1 := by
        intro h0; rw [← h0] at hd_deg2; simp at hd_deg2
      rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    have hlin0 : (∑ n : Fin 4, ψ (φk ((aeval (lowerVec4 (0 : 𝓡) j')) (X (lagW3 n) : MvPolynomial (Vertex 4) K))) *
        ψ (φk ((aeval (lowerVec4 (0 : 𝓡) j')) (tripleLin P n)))).coeff
        (Finsupp.single mp 1 + Finsupp.single mq 1) = 0 := by
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      obtain ⟨cn, hcn⟩ := hlow_eval_const (tripleLin P n) (htl_vars n)
      rw [htriple_X n, hcn, mul_comm, coeff_C_mul, coeff_X]
      have hne : Finsupp.single (⟨missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm,
          weight_missPair _⟩ : Triple) (1 : ℕ) ≠ Finsupp.single mp 1 + Finsupp.single mq 1 := by
        intro h0
        have := congrArg (fun f : Triple →₀ ℕ ↦ f.sum fun _ e ↦ e) h0
        rw [Finsupp.sum_single_index rfl, hd_deg2] at this
        omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
    rw [hcD, hcD0, hlin0, zero_add, zero_add]
    rw [coeff_sum]
    -- Double sum over n < m in Fin 4
    have hterm : ∀ n m : Fin 4,
        (ψ (φk ((aeval (lowerVec4 0 j'))
          (if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)))).coeff
            (Finsupp.single mp 1 + Finsupp.single mq 1) =
        if n < m ∧ (⟨missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm, weight_missPair _⟩ : Triple) = mp ∧
            (⟨missPair j' (j'.succAbove m) (Fin.succAbove_ne j' m).symm, weight_missPair _⟩ : Triple) = mq
            ∨ n < m ∧ (⟨missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm, weight_missPair _⟩ : Triple) = mq ∧
            (⟨missPair j' (j'.succAbove m) (Fin.succAbove_ne j' m).symm, weight_missPair _⟩ : Triple) = mp
        then sCoeff P n m else 0 := by
      intro n m
      by_cases hnm : n < m
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h]
        simp only [map_mul, aeval_C, algebraMap_eq,
          show ∀ c : K, φk (C c) = C c from fun c ↦ elimVarHom_C _ _ _ c,
          show ∀ c : K, ψ (C c) = C c from fun _ ↦ by simp [ψ], htriple_X]
        set tn : Triple := ⟨missPair j' (j'.succAbove n) (Fin.succAbove_ne j' n).symm, weight_missPair _⟩
        set tm : Triple := ⟨missPair j' (j'.succAbove m) (Fin.succAbove_ne j' m).symm, weight_missPair _⟩
        have hmon : C (sCoeff P n m) * X tn * X tm =
            monomial (Finsupp.single tn 1 + Finsupp.single tm 1) (sCoeff P n m) := by
          rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
        rw [hmon, coeff_monomial]
        have hmp_ne_mq : mp ≠ mq := fun heq ↦ by
          have h1 := (missPair_eq_iff hpj.symm hqj.symm).mp (congrArg Subtype.val heq)
          rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact ne_of_lt hpq h
          · exact hqj h.symm
        have htn_ne_tm : tn ≠ tm := fun heq ↦ by
          have h1 := (missPair_eq_iff (Fin.succAbove_ne j' n).symm (Fin.succAbove_ne j' m).symm).mp
            (congrArg Subtype.val heq)
          rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
          · exact ne_of_lt hnm (Fin.succAbove_right_injective h)
          · exact (Fin.succAbove_ne j' m).symm h
        have hiff : Finsupp.single tn (1 : ℕ) + Finsupp.single tm 1 =
            Finsupp.single mp 1 + Finsupp.single mq 1 ↔
            (n < m ∧ tn = mp ∧ tm = mq) ∨ (n < m ∧ tn = mq ∧ tm = mp) := by
          constructor
          · intro heq
            have h1 := congrArg (fun f : Triple →₀ ℕ ↦ f mp) heq
            have h2 := congrArg (fun f : Triple →₀ ℕ ↦ f mq) heq
            simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hmp_ne_mq,
              Ne.symm hmp_ne_mq, ite_false, add_zero, zero_add] at h1 h2
            by_cases htnp : tn = mp
            · left; refine ⟨hnm, htnp, ?_⟩
              by_contra htmq; simp [htnp, hmp_ne_mq, htmq] at h2
            · right; refine ⟨hnm, ?_, ?_⟩
              · by_contra htnq
                have htmp : tm = mp := by by_contra h; simp [htnp, h] at h1
                rw [htmp] at h2; simp [htnq, hmp_ne_mq] at h2
              · by_contra htmp; simp [htnp, htmp] at h1
          · rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
            · rw [h1, h2]
            · rw [h1, h2, add_comm]
        by_cases hc : Finsupp.single tn (1 : ℕ) + Finsupp.single tm 1 =
            Finsupp.single mp 1 + Finsupp.single mq 1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
            ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp hc) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
            ite_eq_right_iff.mpr fun h ↦ absurd h (mt hiff.mpr hc)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm, map_zero, map_zero, map_zero,
          AddMonoidAlgebra.coeff_zero]
        split_ifs with hcond
        · rcases hcond with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h hnm
        · rfl
    by_cases hjj' : j' = j
    · subst j'
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      let n₀ := dIdx j p
      let m₀ := dIdx j q
      have hnm₀ : n₀ < m₀ := dIdx_lt_dIdx hpj hqj hpq
      rw [Finset.sum_eq_single n₀]
      · rw [coeff_sum, Finset.sum_eq_single m₀]
        · rw [hterm n₀ m₀]
          have h1 : (⟨missPair j (j.succAbove n₀) (Fin.succAbove_ne j n₀).symm, weight_missPair _⟩ : Triple) = mp := by
            apply Subtype.ext; simp [mp, n₀, succAbove_dIdx hpj]
          have h2 : (⟨missPair j (j.succAbove m₀) (Fin.succAbove_ne j m₀).symm, weight_missPair _⟩ : Triple) = mq := by
            apply Subtype.ext; simp [mq, m₀, succAbove_dIdx hqj]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨hnm₀, h1, h2⟩) h]
        · intro m _ hmm₀
          rw [hterm n₀ m]
          split_ifs with hcond
          · exfalso
            rcases hcond with ⟨_, _, h2⟩ | ⟨_, h1, _⟩
            · have hsub := (missPair_eq_iff (Fin.succAbove_ne j m).symm hqj.symm).mp (congrArg Subtype.val h2)
              rcases hsub with ⟨_, h⟩ | ⟨h, _⟩
              · exact hmm₀ (by rw [← dIdx_succAbove j m, h])
              · exact hqj h.symm
            · have hsub := (missPair_eq_iff (Fin.succAbove_ne j n₀).symm hqj.symm).mp (congrArg Subtype.val h1)
              rcases hsub with ⟨_, h⟩ | ⟨h, _⟩
              · rw [succAbove_dIdx hpj] at h; exact ne_of_lt hpq h
              · exact hqj h.symm
          · rfl
        · intro hm; exact absurd (Finset.mem_univ m₀) hm
      · intro n _ hnn₀
        rw [coeff_sum]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [hterm n m]
        split_ifs with hcond
        · exfalso
          rcases hcond with ⟨_, h1, _⟩ | ⟨hnm, h1, h2⟩
          · have hsub := (missPair_eq_iff (Fin.succAbove_ne j n).symm hpj.symm).mp (congrArg Subtype.val h1)
            rcases hsub with ⟨_, h⟩ | ⟨h, _⟩
            · exact hnn₀ (by rw [← dIdx_succAbove j n, h])
            · exact hpj h.symm
          · have hsub1 := (missPair_eq_iff (Fin.succAbove_ne j n).symm hqj.symm).mp (congrArg Subtype.val h1)
            have hsub2 := (missPair_eq_iff (Fin.succAbove_ne j m).symm hpj.symm).mp (congrArg Subtype.val h2)
            have hn_eq : j.succAbove n = q := by
              rcases hsub1 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h.symm hqj
            have hm_eq : j.succAbove m = p := by
              rcases hsub2 with ⟨_, h⟩ | ⟨h, _⟩
              · exact h
              · exact absurd h.symm hpj
            have hlt : q < p := by
              rw [← hn_eq, ← hm_eq]
              exact (dIdx_lt_dIdx_iff (Fin.succAbove_ne j n) (Fin.succAbove_ne j m)).mp (by
                rwa [dIdx_succAbove, dIdx_succAbove])
            exact lt_asymm hpq hlt
        · rfl
      · intro hn; exact absurd (Finset.mem_univ n₀) hn
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjj']
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hterm n m]
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · have hsub1 := (missPair_eq_iff (Fin.succAbove_ne j' n).symm hpj.symm).mp (congrArg Subtype.val h1)
          have hsub2 := (missPair_eq_iff (Fin.succAbove_ne j' m).symm hqj.symm).mp (congrArg Subtype.val h2)
          have hj'p : j' = p := by
            rcases hsub1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hjj'
            · exact h
          have hj'q : j' = q := by
            rcases hsub2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hjj'
            · exact h
          exact ne_of_lt hpq (hj'p.symm.trans hj'q)
        · have hsub1 := (missPair_eq_iff (Fin.succAbove_ne j' n).symm hqj.symm).mp (congrArg Subtype.val h1)
          have hsub2 := (missPair_eq_iff (Fin.succAbove_ne j' m).symm hpj.symm).mp (congrArg Subtype.val h2)
          have hj'q : j' = q := by
            rcases hsub1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hjj'
            · exact h
          have hj'p : j' = p := by
            rcases hsub2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hjj'
            · exact h
          exact ne_of_lt hpq (hj'p.symm.trans hj'q)
      · rfl
  -- Compare degree-2 monomials in ψ (hrel_R') to kill sCoeff P (dIdx i k) (dIdx i j)
  have hs_zero : ∀ j ∈ (Finset.univ.erase i).erase k, sCoeff P (dIdx i k) (dIdx i j) = 0 := by
    intro j hj
    have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    -- Pick p < q in Fin 5 \ {j} with {dIdx j p, dIdx j q} = {dIdx i k, dIdx i j}
    let a := dIdx i k
    let b := dIdx i j
    have hab : a ≠ b := fun heq ↦ hjk (dIdx_inj hji hik.symm heq.symm)
    let p' := j.succAbove a
    let q' := j.succAbove b
    have hp'j : p' ≠ j := Fin.succAbove_ne j a
    have hq'j : q' ≠ j := Fin.succAbove_ne j b
    have hp'q' : p' ≠ q' := fun heq ↦ hab (Fin.succAbove_right_injective heq)
    obtain ⟨p, q, hpj, hqj, hpq, hseq⟩ : ∃ (p q : Fin 5) (hpj : p ≠ j) (hqj : q ≠ j),
        p < q ∧ sCoeff P (dIdx j p) (dIdx j q) = sCoeff P a b := by
      rcases lt_or_gt_of_ne hp'q' with hlt | hgt
      · exact ⟨p', q', hp'j, hq'j, hlt, by simp [p', q', dIdx_succAbove]⟩
      · exact ⟨q', p', hq'j, hp'j, hgt, by rw [sCoeff_symm]; simp [p', q', dIdx_succAbove]⟩
    let mp : Triple := ⟨missPair j p hpj.symm, weight_missPair hpj.symm⟩
    let mq : Triple := ⟨missPair j q hqj.symm, weight_missPair hqj.symm⟩
    have hψ_rel := congrArg (fun f : MvPolynomial Triple K ↦
      f.coeff (Finsupp.single mp 1 + Finsupp.single mq 1)) (congrArg ψ hrel_R')
    simp only [map_mul, map_prod, map_sum, hψ_L, show ∀ c : K, ψ (C c) = C c from fun _ ↦ by simp [ψ]] at hψ_rel
    -- LHS has totalDegree ≤ 1, so its degree-2 coeff is 0
    have hlhs0 : (ψ (φk (upperC P i k)) *
        ∏ l ∈ (Finset.univ.erase i).erase k, C (MvPolynomial.eval a₀ (φk (lowerA4 (polyFn P) l)))).coeff
          (Finsupp.single mp 1 + Finsupp.single mq 1) = 0 := by
      rw [← map_prod, mul_comm, coeff_C_mul]
      have hdeg2 : (Finsupp.single mp (1 : ℕ) + Finsupp.single mq 1).sum (fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      have hzero : (ψ (φk (upperC P i k))).coeff (Finsupp.single mp 1 + Finsupp.single mq 1) = 0 := by
        by_contra hc
        have hle := (le_totalDegree (mem_support_iff.mpr hc)).trans hψ_C_deg
        omega
      rw [hzero, mul_zero]
    rw [hlhs0, coeff_sum] at hψ_rel
    rw [Finset.sum_eq_single j] at hψ_rel
    · rw [← map_prod, mul_assoc, mul_comm (ψ (φk (lowerB4 (polyFn P) j))), ← mul_assoc, ← map_mul,
        coeff_C_mul, hψ_M_coeff j hpj hqj hpq j, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hseq] at hψ_rel
      have hprod_ne : (∏ l ∈ ((Finset.univ.erase i).erase k).erase j,
          MvPolynomial.eval a₀ (φk (lowerA4 (polyFn P) l))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l hl ↦
          ha₀ l (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1, Finset.mem_univ l⟩)
      have hsq : sCoeff P a b * sCoeff P a b = 0 := by
        have h1 : (sCoeff P a b * sCoeff P a b) *
            (∏ l ∈ ((Finset.univ.erase i).erase k).erase j,
              MvPolynomial.eval a₀ (φk (lowerA4 (polyFn P) l))) = 0 := by
          linear_combination -hψ_rel
        exact (mul_eq_zero.mp h1).resolve_right hprod_ne
      exact mul_self_eq_zero.mp hsq
    · intro j' _ hj'j
      rw [← map_prod, mul_assoc, mul_comm (ψ (φk (lowerB4 (polyFn P) j'))), ← mul_assoc, ← map_mul,
        coeff_C_mul, hψ_M_coeff j hpj hqj hpq j', ite_eq_right_iff.mpr fun h ↦ absurd h hj'j, mul_zero]
    · intro hj'; exact absurd hj hj'
  -- Now φk (upperC P i k) = 0, hence L_k ∣ upperC P i k, hence upperC P i k = C μ * L_k
  have hφk_C : φk (upperC P i k) = 0 := by
    have hR0 : (∑ j ∈ (Finset.univ.erase i).erase k,
        C (sCoeff P (dIdx i k) (dIdx i j)) * φk (lowerB4 (polyFn P) j) *
          ∏ l ∈ ((Finset.univ.erase i).erase k).erase j, φk (lowerA4 (polyFn P) l)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [hs_zero j hj]
    rw [hR0] at hrel_R'
    have hprod_ne : (∏ l ∈ (Finset.univ.erase i).erase k, φk (lowerA4 (polyFn P) l)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ hφk_Lj l (Finset.mem_erase.mp hl).1
    exact (mul_eq_zero.mp hrel_R').resolve_right hprod_ne
  obtain ⟨μ, hμ⟩ := eq_C_mul_of_dvd_totalDegree_le_one
    (totalDegree_lowerA4_le h.isQuadric k) (totalDegree_upperC_le P i k) hcy ((hφk_zero _).mp hφk_C)
  -- Compare coeff of y = lowerInit k v₀: LHS = 0 (since y.val i = false), RHS = μ * hCoeff P v₀
  have hμ0 : μ = 0 := by
    have hc := congrArg (fun f : 𝓡 ↦ f.coeff (Finsupp.single y 1)) hμ
    rw [coeff_upperC_of_val_false P i k hyi, coeff_C_mul] at hc
    exact (mul_eq_zero.mp hc.symm).resolve_right hcy
  have hC0 : upperC P i k = 0 := by rw [hμ, hμ0, map_zero, zero_mul]
  -- Now pderiv (lagW3 (dIdx i k)) P = 0, contradicting h.fullSupport!
  let n₀ : Fin 4 := dIdx i k
  have hpderiv0 : pderiv (lagW3 n₀) P = 0 := by
    rw [pderiv_eq_of_isQuadric h.isQuadric (lagW3 n₀)]
    have hlin0 : linCoeff P (lagW3 n₀) = 0 := by
      rw [← coeff_zero_upperC P i k, hC0]; simp
    rw [hlin0, map_zero, zero_add]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rcases vertex4_cases w with hw | ⟨m, rfl⟩ | rfl
    · have hq0 : quadCoeff P (lagW3 n₀) w = 0 := by
        rw [← coeff_upperC_upperInit P i k hw, hC0]; simp
      simp [hq0]
    · by_cases hmn : m = n₀
      · subst hmn; simp [quadCoeff_self]
      · let j : Fin 5 := i.succAbove m
        have hji : j ≠ i := Fin.succAbove_ne i m
        have hjk : j ≠ k := fun heq ↦ hmn (by
          have := dIdx_succAbove i m
          rw [← this]; change dIdx i j = dIdx i k; rw [heq])
        have hjmem : j ∈ (Finset.univ.erase i).erase k :=
          Finset.mem_erase.mpr ⟨hjk, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩⟩
        have hs0 := hs_zero j hjmem
        have hd : dIdx i j = m := dIdx_succAbove i m
        rw [hd] at hs0
        simp [show quadCoeff P (lagW3 n₀) (lagW3 m) = 0 from hs0]
    · rw [quadCoeff_symm, show quadCoeff P top4V (lagW3 n₀) = rCoeff P n₀ from rfl, hr n₀,
        map_zero, zero_mul]
  have hdeg0 : P.degreeOf (lagW3 n₀) = 0 := by
    have h1 := h.multiAffine (lagW3 n₀)
    by_contra hne
    have hdeg1 : P.degreeOf (lagW3 n₀) = 1 := by omega
    have hmem : lagW3 n₀ ∈ P.vars := h.fullSupport (lagW3 n₀)
    -- If pderiv v P = 0 and degreeOf v P ≤ 1, then v ∉ P.vars!
    obtain ⟨m, hm, hmv⟩ := (mem_vars_iff_mem_support (lagW3 n₀)).mp hmem
    have hmv1 : m (lagW3 n₀) = 1 := by
      have hpos : 0 < m (lagW3 n₀) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmv)
      have hle : m (lagW3 n₀) ≤ 1 := (monomial_le_degreeOf (lagW3 n₀) hm).trans h1
      omega
    let m' : Vertex 4 →₀ ℕ := m - Finsupp.single (lagW3 n₀) 1
    have hm_eq : m' + Finsupp.single (lagW3 n₀) 1 = m := by
      ext u
      by_cases hu : u = lagW3 n₀
      · subst hu; simp [m', hmv1]
      · simp [m', hu]
    have hpc := congrArg (fun f : MvPolynomial (Vertex 4) K ↦ f.coeff m') hpderiv0
    rw [coeff_pderiv, hm_eq] at hpc
    have hm'0 : m' (lagW3 n₀) = 0 := by simp [m', hmv1]
    simp only [hm'0, Nat.cast_zero, zero_add, mul_one] at hpc
    exact mem_support_iff.mp hm hpc
  exact mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport (lagW3 n₀)) hdeg0

end Z0

end IntegrableSystems.BHCC.Quadric
