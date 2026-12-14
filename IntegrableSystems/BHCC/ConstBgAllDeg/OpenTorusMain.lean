module

public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg2Mobius
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4Main
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusHighDeg
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Main
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Main
public import IntegrableSystems.BHCC.AllMinusAllDeg.FormalConsistencyQ
public import IntegrableSystems.BHCC.AllMinusAllDeg.E1Exclusion
public import IntegrableSystems.BHCC.PolynomialSeriesCompletion
public import IntegrableSystems.BHCC.AffineCubeConjugacy

/-!
# Complete All-Degree Open-Torus Classification and BHCC Exclusion (`OpenTorusMain`)

Final unconditional, kernel-checked assembly of O1 Track 3B across the ENTIRE open Segre 4-torus
`(Kˣ)⁴ \ {±1}⁴` in ALL degrees `d ≤ 16`:

1. `open_torus_all_degree_classification`:
   Over ANY field `K` of characteristic zero and at EVERY Segre gradient `r ∈ (Kˣ)⁴ \ {±1}⁴`,
   every multiaffine polynomial `P : MvPolynomial (Vertex 4) K` satisfying `Consistent5 (polyFn P)`,
   `eval 0 P = 0`, and `∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v)` is a common Möbius
   transform of the linear Segre polynomial:
     `∃ t : K, P = mobiusTransform t (linPolySegre r)`.
2. `not_e1Edge_of_mobius_linPolySegre`:
   Every irreducible `mobiusTransform t (linPolySegre r)` (`∀ i, r i ≠ 0`) admits an explicit
   direction-0 potential lift with edge potential
   `φ_{r₀, t}(a, b) = (r₀ a + b + (r₀ + 1) t a b) / ((1 + t a)(1 + t b))`,
   hence fails `E1Edge`.
3. `not_isBHCCPoly_of_openTorus_constantRoot`:
   Over any algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P` of ANY
   total degree `d ≤ 16` admits a regular constant root `c` whose gradient is a nonzero multiple
   of `segreGrad r` for ANY `r ∈ (Kˣ)⁴ \ {±1}⁴`.

Zero `sorry`, zero `admit`, zero `native_decide`; axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstBgAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg2
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. All-degree formal-jet bridge from `HasFormalCompletion` -/

private theorem coeff_homogSqPart_gt' {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) (k n : ℕ) (f : Vertex 4 → PowerSeries K)
    (hf0 : ∀ v, PowerSeries.constantCoeff (f v) = 0) (hkn : n < k) :
    PowerSeries.coeff n (eval₂ PowerSeries.C f (homogSqPart k P)) = 0 := by
  classical
  unfold homogSqPart
  rw [eval₂_sum, map_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  rw [eval₂_mul, eval₂_C, eval₂_prod, PowerSeries.coeff_C_mul]
  have hprod : ∀ (T : Finset (Vertex 4)) (m : ℕ), m < T.card →
      PowerSeries.coeff m (∏ v ∈ T, f v) = 0 := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro m hm; simp at hm
    | insert a T ha ih =>
      intro m hm
      rw [Finset.card_insert_of_notMem ha] at hm
      rw [Finset.prod_insert ha, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hp' := Finset.mem_antidiagonal.mp hp
      rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
      · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hf0 a, zero_mul]
      · rw [ih p.2 (by omega), mul_zero]
  simp only [eval₂_X]
  rw [hprod S n (by omega), mul_zero]

private theorem coeff_homogSqPart_eq' {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) (d : ℕ) (f : Vertex 4 → PowerSeries K)
    (hf0 : ∀ v, PowerSeries.constantCoeff (f v) = 0) :
    PowerSeries.coeff d (eval₂ PowerSeries.C f (homogSqPart d P)) =
      eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogSqPart d P) := by
  classical
  unfold homogSqPart
  rw [eval₂_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  rw [eval₂_mul, eval₂_C, eval₂_prod, PowerSeries.coeff_C_mul, map_mul, eval_C]
  rw [map_prod (eval (fun v ↦ PowerSeries.coeff 1 (f v)))]
  simp only [eval₂_X, eval_X]
  congr 1
  have hprod : ∀ (T : Finset (Vertex 4)),
      PowerSeries.coeff T.card (∏ v ∈ T, f v) = ∏ v ∈ T, PowerSeries.coeff 1 (f v) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha,
        PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (1, T.card)]
      · rw [ih]
      · intro p hp hne
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, PowerSeries.coeff_zero_eq_constantCoeff, hf0 a, zero_mul]
        · have hlt : p.2 < T.card := by
            by_contra hge
            apply hne
            ext <;> dsimp <;> omega
          have hzero : ∀ (U : Finset (Vertex 4)) (m : ℕ), m < U.card →
              PowerSeries.coeff m (∏ v ∈ U, f v) = 0 := by
            intro U
            induction U using Finset.induction_on with
            | empty => intro m hm; simp at hm
            | insert b U hb ihU =>
              intro m hm
              rw [Finset.card_insert_of_notMem hb] at hm
              rw [Finset.prod_insert hb, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun q hq ↦ ?_
              have hq' := Finset.mem_antidiagonal.mp hq
              rcases Nat.eq_zero_or_pos q.1 with h0 | hpos
              · rw [h0, PowerSeries.coeff_zero_eq_constantCoeff, hf0 b, zero_mul]
              · rw [ihU q.2 (by omega), mul_zero]
          rw [hzero T p.2 hlt, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
  rw [← hcard, hprod S]

/-- General all-degree formal-jet bridge from `HasFormalCompletion P` (preserved under Möbius!). -/
theorem consecDefect_eq_zero_of_hasFormalCompletion {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {d : ℕ} (hd : 2 ≤ d)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hfc : HasFormalCompletion P)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hlow_zero : ∀ k : ℕ, 2 ≤ k → k < d → homogSqPart k P = 0)
    (e : Fin 26 → K) (face : Fin 4) :
    consecDefect r (homogSqPart d P) e face = 0 := by
  let a : InitialData 4 (PowerSeries K) := fun u ↦
    PowerSeries.C (match initIdxOpt (vtx5Bit u.val) with | some idx => e idx | none => 0) * PowerSeries.X
  have ha : ∀ u, PowerSeries.constantCoeff (a u) = 0 := fun u ↦ by simp [a]
  obtain ⟨x, hx_init, hx_const, hx_face⟩ := hfc a ha
  have hhom1 : homogSqPart 1 P = ∑ v : Vertex 4, C (segreGrad r (vtxBit v)) * X v := by
    rw [homogSqPart_one_deg]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hg v]
  have hhom0 : homogSqPart 0 P = 0 := by rw [homogSqPart_zero_deg, h0, map_zero]
  have hcard16 : Fintype.card (Vertex 4) = 16 := by decide
  have hface_coeff : ∀ (n : ℕ) (i : Fin 5) (b : Bool),
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P) = 0 :=
    fun n i b ↦ by rw [hx_face i b, map_zero]
  have hlin_part : ∀ (n : ℕ) (i : Fin 5) (b : Bool),
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 1 P)) =
        ∑ v : Fin 16, segreGrad r v * PowerSeries.coeff n (x (vtx5 (insertBit v i b))) := by
    intro n i b
    rw [hhom1, eval₂_sum, map_sum]
    simp only [eval₂_mul, eval₂_C, eval₂_X, PowerSeries.coeff_C_mul]
    symm
    exact Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad r v * PowerSeries.coeff n (x (vtx5 (insertBit v i b))))
      (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * PowerSeries.coeff n (x (Fin.insertNth i b v)))
      (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, vtx_insertBit_eq'])
  let x1 : Fin 32 → K := fun w ↦ PowerSeries.coeff 1 (x (vtx5 w))
  have hx1_init : ∀ u : Fin 26, x1 (initBit u) = e u := by
    intro u
    have hi := hx_init ⟨vtx5 (initBit u), initBit_vtx5' u⟩
    dsimp only [x1]; rw [hi]
    have hbit : vtx5Bit (vtx5 (initBit u)) = initBit u := vtx5Bit_vtx5 _
    have hopt : initIdxOpt (initBit u) = some u := (initIdxOpt_some_iff _ _).mpr rfl
    simp [a, hbit, hopt]
  have hx1_face : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad r v * x1 (insertBit v i b) = 0 := by
    intro i b
    have h1 := hface_coeff 1 i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at h1
    rw [Finset.sum_eq_single 1] at h1
    · rwa [hlin_part 1 i b] at h1
    · intro k _ hne
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [hhom0, eval₂_zero, map_zero]
      · exact coeff_homogSqPart_gt' P k 1 _ (fun v ↦ hx_const _) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hx1_eq : ∀ w : Fin 32, x1 w = linSolTorus r e w := by
    have hu := linSolTorus_unique (fun j ↦ hx1_face j false) (hx1_face 0 true)
    have he : (fun u ↦ x1 (initBit u)) = e := funext hx1_init
    rw [he] at hu
    exact congrFun hu
  let xd : Fin 32 → K := fun w ↦ PowerSeries.coeff d (x (vtx5 w))
  have hxd_init : ∀ u : Fin 26, xd (initBit u) = 0 := by
    intro u
    have hi := hx_init ⟨vtx5 (initBit u), initBit_vtx5' u⟩
    dsimp only [xd]; rw [hi]
    have hne1 : d ≠ 1 := by omega
    simp only [a, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hne1, mul_zero]
  let Fval (i : Fin 5) (side : Bool) : K :=
    eval (faceEval (linSolTorus r e) i side) (homogSqPart d P)
  have hxd_face : ∀ (i : Fin 5) (b : Bool),
      (∑ v : Fin 16, segreGrad r v * xd (insertBit v i b)) + Fval i b = 0 := by
    intro i b
    have hdf := hface_coeff d i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at hdf
    by_cases hd16 : d ≤ 16
    · have h1d : ({1, d} : Finset ℕ) ⊆ Finset.range 17 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; omega
      have hsum1d : ∑ k ∈ Finset.range 17,
            PowerSeries.coeff d (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart k P)) =
          PowerSeries.coeff d (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 1 P)) +
          PowerSeries.coeff d (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart d P)) := by
        rw [← Finset.sum_subset h1d]
        · rw [Finset.sum_pair (by omega)]
        · intro k _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · rw [hhom0, eval₂_zero, map_zero]
          · by_cases hlt : k < d
            · rw [hlow_zero k (by omega) hlt, eval₂_zero, map_zero]
            · exact coeff_homogSqPart_gt' P k d _ (fun v ↦ hx_const _) (by omega)
      rw [hsum1d, hlin_part d i b, coeff_homogSqPart_eq' P d _ (fun v ↦ hx_const _)] at hdf
      have harg : (fun v : Vertex 4 ↦ PowerSeries.coeff 1 (x (Fin.insertNth i b v))) =
          faceEval (linSolTorus r e) i b := by
        funext v
        have h1 : Fin.insertNth i b v = vtx5 (insertBit (vtxBit v) i b) := by
          rw [vtx_insertBit_eq', vtx_vtxBit]
        rw [h1]
        exact hx1_eq (insertBit (vtxBit v) i b)
      rw [harg] at hdf
      exact hdf
    · have hhomd0 : homogSqPart d P = 0 := by
        unfold homogSqPart
        have hempty : ((Finset.univ : Finset (Vertex 4)).powersetCard d) = ∅ := by
          rw [Finset.powersetCard_eq_empty]
          rw [Finset.card_univ, hcard16]; omega
        rw [hempty, Finset.sum_empty]
      rw [Finset.sum_eq_single 1] at hdf
      · rw [hlin_part d i b] at hdf
        simpa [Fval, hhomd0] using hdf
      · intro k hk hne
        have hklt : k < 17 := Finset.mem_range.mp hk
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [hhom0, eval₂_zero, map_zero]
        · rw [hlow_zero k (by omega) (by omega), eval₂_zero, map_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hxd_low : ∀ j : Fin 5, xd (insertBit 15 j false) = -Fval j false := by
    intro j
    have hf := hxd_face j false
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * xd (insertBit v j false) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' j v (Finset.ne_of_mem_erase hv))
      rw [← (initIdxOpt_some_iff _ _).mp hidx, hxd_init idx, mul_zero]
    rw [hrest, add_zero] at hf
    linear_combination hf
  have hxd_up : ∀ i : Fin 5, xd 31 = -Fval i true + ∑ m : Fin 4, r m * Fval (i.succAbove m) false := by
    intro i
    have hf := hxd_face i true
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true'] at hf
    have hsub : Finset.univ.image lagIdx ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
      intro v hv; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_erase.mpr ⟨by revert m; decide, Finset.mem_univ _⟩
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * xd (insertBit v i true) =
        -∑ m : Fin 4, r m * Fval (i.succAbove m) false := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ lagIdx_injective' h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have ⟨hnone, hne31, hmiss⟩ := lagIdx_not_init' i m
        rw [w4_eq_insertBit_top' _ hnone hne31, hmiss, hxd_low, segreGrad_lagIdx]; ring
      · intro v hv hnot
        have hnl : ∀ m : Fin 4, v ≠ lagIdx m := fun m h ↦
          hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (init_of_ne_lagIdx' i v (Finset.ne_of_mem_erase hv) hnl)
        rw [← (initIdxOpt_some_iff _ _).mp hidx, hxd_init idx, mul_zero]
    rw [hrest] at hf
    linear_combination hf
  have hdiff := (hxd_up face.castSucc).symm.trans (hxd_up face.succ)
  have hsum_diff : (∑ m : Fin 4, r m * Fval (face.castSucc.succAbove m) false) -
      (∑ m : Fin 4, r m * Fval (face.succ.succAbove m) false) =
      r face * (Fval face.succ false - Fval face.castSucc false) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single face]
    · rw [show face.castSucc.succAbove face = face.succ by simp [Fin.succAbove],
          show face.succ.succAbove face = face.castSucc by simp [Fin.succAbove]]; ring
    · intro m _ hne
      have hsame_all : ∀ (f m' : Fin 4), m' ≠ f → f.succ.succAbove m' = f.castSucc.succAbove m' := by decide
      rw [hsame_all face m hne, sub_self]
    · intro h; exact absurd (Finset.mem_univ face) h
  unfold consecDefect
  change Fval face.castSucc true - Fval face.succ true +
    r face * (Fval face.castSucc false - Fval face.succ false) = 0
  linear_combination -hdiff + hsum_diff

/-! ## 2. Degree-3 open-torus rigidity from `consecDefect` (reusing public `TorusDeg3.Chart0/Chart1`) -/

private def deg3Chart0Inits : List (List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26)) :=
  [Chart0.initChunk0, Chart0.initChunk1, Chart0.initChunk2, Chart0.initChunk3,
   Chart0.initChunk4, Chart0.initChunk5, Chart0.initChunk6, Chart0.initChunk7]

private def deg3Chart0Steps : List (List BankStep) :=
  [Chart0.stepChunk0, Chart0.stepChunk1, Chart0.stepChunk2, Chart0.stepChunk3, Chart0.stepChunk4,
   Chart0.stepChunk5, Chart0.stepChunk6, Chart0.stepChunk7, Chart0.stepChunk8, Chart0.stepChunk9,
   Chart0.stepChunk10, Chart0.stepChunk11, Chart0.stepChunk12, Chart0.stepChunk13, Chart0.stepChunk14,
   Chart0.stepChunk15, Chart0.stepChunk16, Chart0.stepChunk17, Chart0.stepChunk18, Chart0.stepChunk19,
   Chart0.stepChunk20, Chart0.stepChunk21, Chart0.stepChunk22, Chart0.stepChunk23, Chart0.stepChunk24,
   Chart0.stepChunk25, Chart0.stepChunk26, Chart0.stepChunk27]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem deg3_c0_cov_ok : checkCoverage 604 7399 deg3Chart0Inits deg3Chart0Steps = true := by
  decide +kernel

private def deg3Chart1Inits : List (List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26)) :=
  [Chart1.initChunk0, Chart1.initChunk1, Chart1.initChunk2, Chart1.initChunk3, Chart1.initChunk4,
   Chart1.initChunk5, Chart1.initChunk6, Chart1.initChunk7, Chart1.initChunk8]

private def deg3Chart1LowSteps : List (List BankStep) :=
  [Chart1.stepChunk0, Chart1.stepChunk1, Chart1.stepChunk2, Chart1.stepChunk3, Chart1.stepChunk4,
   Chart1.stepChunk5, Chart1.stepChunk6, Chart1.stepChunk7, Chart1.stepChunk8, Chart1.stepChunk9,
   Chart1.stepChunk10, Chart1.stepChunk11, Chart1.stepChunk12, Chart1.stepChunk13, Chart1.stepChunk14,
   Chart1.stepChunk15, Chart1.stepChunk16, Chart1.stepChunk17, Chart1.stepChunk18, Chart1.stepChunk19,
   Chart1.stepChunk20, Chart1.stepChunk21, Chart1.stepChunk22, Chart1.stepChunk23, Chart1.stepChunk24,
   Chart1.stepChunk25, Chart1.stepChunk26, Chart1.stepChunk27, Chart1.stepChunk28, Chart1.stepChunk29,
   Chart1.stepChunk30, Chart1.stepChunk31]

private def deg3Chart1HighSteps : List (List BankStep) := [Chart1.stepChunk33, Chart1.stepChunk34]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem deg3_c1_cov_init_ok :
    (deg3Chart1Inits.flatMap (·.map Prod.fst) == List.range 643) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem deg3_c1_cov_low_ok :
    (deg3Chart1LowSteps.flatMap (·.map BankStep.targetIdx) == (List.range (8175 - 643)).map (· + 643)) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem deg3_c1_cov_high_ok :
    (deg3Chart1HighSteps.flatMap (·.map BankStep.targetIdx) == (List.range (8274 - 8185)).map (· + 8185)) = true := by
  decide +kernel

private theorem cubicConsecDefect_eq_consecDefect {K : Type*} [CommRing K]
    (r : Fin 4 → K) (P : MvPolynomial (Vertex 4) K) (e : Fin 26 → K) (face : Fin 4) :
    cubicConsecDefect r (cubicCoeffs P) e face = consecDefect r (homogSqPart 3 P) e face := by
  have heval : ∀ (i : Fin 5) (side : Bool),
      eval (faceEval (linSolTorus r e) i side) (homogSqPart 3 P) =
        ∑ k : Fin 560, cubicCoeffs P k *
          (linSolTorus r e (insertBit (tripleOf k).1 i side) *
           linSolTorus r e (insertBit (tripleOf k).2.1 i side) *
           linSolTorus r e (insertBit (tripleOf k).2.2 i side)) := by
    intro i side
    rw [homogSqPart_three_eq_sum_triples]
    simp only [map_sum, map_mul, eval_C, eval_X, faceEval, vtxBit_vtx]
  unfold cubicConsecDefect consecDefect
  dsimp only
  rw [heval, heval, heval, heval]

private theorem deg3_eq_zero_of_chart0_defect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0) (hne1 : r 0 ≠ 1) (hneneg1 : r 0 ≠ -1)
    {P : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 3 P) e face = 0) :
    homogSqPart 3 P = 0 := by
  have hcdef : ∀ (e : Fin 26 → K) (face : Fin 4), cubicConsecDefect r (cubicCoeffs P) e face = 0 :=
    fun e face ↦ (cubicConsecDefect_eq_consecDefect r P e face).trans (hdef e face)
  have hguards := eval_deg3Guards_ne_zero (axis := 0) hr hne1 hneneg1
  have hcov := deg3_c0_cov_ok
  simp only [checkCoverage, Bool.and_eq_true, beq_iff_eq] at hcov
  obtain ⟨hinit_range, hstep_range⟩ := hcov
  have hinit_all : ∀ ch ∈ deg3Chart0Inits, checkInitChunk Chart0.bank ch = true := by
    unfold deg3Chart0Inits; intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Chart0.init0_ok
    · exact Chart0.init1_ok
    · exact Chart0.init2_ok
    · exact Chart0.init3_ok
    · exact Chart0.init4_ok
    · exact Chart0.init5_ok
    · exact Chart0.init6_ok
    · exact Chart0.init7_ok
  have hstep_all : ∀ ch ∈ deg3Chart0Steps, checkStepChunk Chart0.bank (deg3Guards 0) ch = true := by
    unfold deg3Chart0Steps; intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Chart0.step0_ok
    · exact Chart0.step1_ok
    · exact Chart0.step2_ok
    · exact Chart0.step3_ok
    · exact Chart0.step4_ok
    · exact Chart0.step5_ok
    · exact Chart0.step6_ok
    · exact Chart0.step7_ok
    · exact Chart0.step8_ok
    · exact Chart0.step9_ok
    · exact Chart0.step10_ok
    · exact Chart0.step11_ok
    · exact Chart0.step12_ok
    · exact Chart0.step13_ok
    · exact Chart0.step14_ok
    · exact Chart0.step15_ok
    · exact Chart0.step16_ok
    · exact Chart0.step17_ok
    · exact Chart0.step18_ok
    · exact Chart0.step19_ok
    · exact Chart0.step20_ok
    · exact Chart0.step21_ok
    · exact Chart0.step22_ok
    · exact Chart0.step23_ok
    · exact Chart0.step24_ok
    · exact Chart0.step25_ok
    · exact Chart0.step26_ok
    · exact Chart0.step27_ok
  have hbank_lt : ∀ idx, idx < 7399 → linEval (extR r) (extC (cubicCoeffs P)) (Chart0.bank.get idx) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hlt
      by_cases hi : idx < 604
      · have hmem : idx ∈ deg3Chart0Inits.flatMap (·.map Prod.fst) := by
          rw [hinit_range]; exact List.mem_range.mpr hi
        rw [List.mem_flatMap] at hmem; obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'; obtain ⟨s, hs, rfl⟩ := hmem'
        have hok := List.all_eq_true.mp (hinit_all ch hch) s hs
        rw [← linEval_of_linBeq hok]
        exact linEval_deg3PolarRow_eq_zero_of_defect hcdef s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      · have hmem : idx ∈ deg3Chart0Steps.flatMap (·.map BankStep.targetIdx) := by
          rw [hstep_range, List.mem_map]; exact ⟨idx - 604, List.mem_range.mpr (by omega), by omega⟩
        rw [List.mem_flatMap] at hmem; obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'; obtain ⟨s, hs, hs_eq⟩ := hmem'
        have hok := List.all_eq_true.mp (hstep_all ch hch) s hs
        rw [← hs_eq]
        exact linEval_bank_get_of_checkBankStep hguards (fun j hj ↦ ih j (by omega) (by omega)) hok
  have hbank_all : ∀ idx, linEval (extR r) (extC (cubicCoeffs P)) (Chart0.bank.get idx) = 0 := by
    intro idx
    by_cases hlt : idx < 7399
    · exact hbank_lt idx hlt
    · have hge : ∀ j, j ≥ 7399 → Chart0.bank.get j = [] := by
        intro j hj
        unfold NodeBank.get Chart0.bank
        by_cases hsh : j >>> 9 < 15
        · have h14 : j >>> 9 = 14 := by omega
          have hand : j &&& 511 = j % 512 := by
            rw [show (511 : ℕ) = 2 ^ 9 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hslot : j &&& 511 ≥ 231 := by
            have : (j >>> 9) * 512 + (j &&& 511) = j := by rw [Nat.shiftRight_eq_div_pow, hand]; omega
            omega
          have hslot_lt : j &&& 511 < 512 := by rw [hand]; exact Nat.mod_lt _ (by decide)
          rw [h14]
          have hall_empty : ∀ s : Fin 512, s.val ≥ 231 →
              RowTrie.get shardDepth Chart0.shard14 s.val = [] := by decide +kernel
          exact hall_empty ⟨j &&& 511, hslot_lt⟩ hslot
        · have hnone : [Chart0.shard0, Chart0.shard1, Chart0.shard2, Chart0.shard3, Chart0.shard4,
              Chart0.shard5, Chart0.shard6, Chart0.shard7, Chart0.shard8, Chart0.shard9,
              Chart0.shard10, Chart0.shard11, Chart0.shard12, Chart0.shard13, Chart0.shard14].getD (j >>> 9) .empty = .empty := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
          rw [hnone]; rfl
      rw [hge idx (by omega)]; rfl
  have hz := eq_zero_of_checkTriangular hguards hbank_all Chart0.tri_ok
  rw [homogSqPart_three_eq_sum_triples]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : cubicCoeffs P k = 0 := by simpa [extC, k.isLt] using hz k
  rw [hk, map_zero, zero_mul]

private theorem deg3_eq_zero_of_chart1_defect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0) (hne1 : r 1 ≠ 1) (hneneg1 : r 1 ≠ -1)
    {P : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 3 P) e face = 0) :
    homogSqPart 3 P = 0 := by
  have hcdef : ∀ (e : Fin 26 → K) (face : Fin 4), cubicConsecDefect r (cubicCoeffs P) e face = 0 :=
    fun e face ↦ (cubicConsecDefect_eq_consecDefect r P e face).trans (hdef e face)
  have hguards := eval_deg3Guards_ne_zero (axis := 1) hr hne1 hneneg1
  have hinit_all : ∀ ch ∈ deg3Chart1Inits, checkInitChunk Chart1.bank ch = true := by
    unfold deg3Chart1Inits; intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Chart1.init0_ok
    · exact Chart1.init1_ok
    · exact Chart1.init2_ok
    · exact Chart1.init3_ok
    · exact Chart1.init4_ok
    · exact Chart1.init5_ok
    · exact Chart1.init6_ok
    · exact Chart1.init7_ok
    · exact Chart1.init8_ok
  have hlow_all : ∀ ch ∈ deg3Chart1LowSteps, checkStepChunk Chart1.bank (deg3Guards 1) ch = true := by
    unfold deg3Chart1LowSteps; intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Chart1.step0_ok
    · exact Chart1.step1_ok
    · exact Chart1.step2_ok
    · exact Chart1.step3_ok
    · exact Chart1.step4_ok
    · exact Chart1.step5_ok
    · exact Chart1.step6_ok
    · exact Chart1.step7_ok
    · exact Chart1.step8_ok
    · exact Chart1.step9_ok
    · exact Chart1.step10_ok
    · exact Chart1.step11_ok
    · exact Chart1.step12_ok
    · exact Chart1.step13_ok
    · exact Chart1.step14_ok
    · exact Chart1.step15_ok
    · exact Chart1.step16_ok
    · exact Chart1.step17_ok
    · exact Chart1.step18_ok
    · exact Chart1.step19_ok
    · exact Chart1.step20_ok
    · exact Chart1.step21_ok
    · exact Chart1.step22_ok
    · exact Chart1.step23_ok
    · exact Chart1.step24_ok
    · exact Chart1.step25_ok
    · exact Chart1.step26_ok
    · exact Chart1.step27_ok
    · exact Chart1.step28_ok
    · exact Chart1.step29_ok
    · exact Chart1.step30_ok
    · exact Chart1.step31_ok
  have hhigh_all : ∀ ch ∈ deg3Chart1HighSteps, checkStepChunk Chart1.bank (deg3Guards 1) ch = true := by
    unfold deg3Chart1HighSteps; intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · exact Chart1.step33_ok
    · exact Chart1.step34_ok
  have hinit_range := beq_iff_eq.mp deg3_c1_cov_init_ok
  have hlow_range := beq_iff_eq.mp deg3_c1_cov_low_ok
  have hhigh_range := beq_iff_eq.mp deg3_c1_cov_high_ok
  have hbank_lt : ∀ idx, idx < 8274 → linEval (extR r) (extC (cubicCoeffs P)) (Chart1.bank.get idx) = 0 := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hlt
      by_cases hi : idx < 643
      · have hmem : idx ∈ deg3Chart1Inits.flatMap (·.map Prod.fst) := by
          rw [hinit_range]; exact List.mem_range.mpr hi
        rw [List.mem_flatMap] at hmem; obtain ⟨ch, hch, hmem'⟩ := hmem
        rw [List.mem_map] at hmem'; obtain ⟨s, hs, rfl⟩ := hmem'
        have hok := List.all_eq_true.mp (hinit_all ch hch) s hs
        rw [← linEval_of_linBeq hok]
        exact linEval_deg3PolarRow_eq_zero_of_defect hcdef s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2
      · by_cases hlo : idx < 8175
        · have hmem : idx ∈ deg3Chart1LowSteps.flatMap (·.map BankStep.targetIdx) := by
            rw [hlow_range, List.mem_map]; exact ⟨idx - 643, List.mem_range.mpr (by omega), by omega⟩
          rw [List.mem_flatMap] at hmem; obtain ⟨ch, hch, hmem'⟩ := hmem
          rw [List.mem_map] at hmem'; obtain ⟨s, hs, hs_eq⟩ := hmem'
          have hok := List.all_eq_true.mp (hlow_all ch hch) s hs
          rw [← hs_eq]
          exact linEval_bank_get_of_checkBankStep hguards (fun j hj ↦ ih j (by omega) (by omega)) hok
        · by_cases hmid : idx < 8185
          · exact Chart1.step32_linEval_zero hguards (fun j hj ↦ ih j (by omega) (by omega)) idx (by omega) hmid
          · have hmem : idx ∈ deg3Chart1HighSteps.flatMap (·.map BankStep.targetIdx) := by
              rw [hhigh_range, List.mem_map]; exact ⟨idx - 8185, List.mem_range.mpr (by omega), by omega⟩
            rw [List.mem_flatMap] at hmem; obtain ⟨ch, hch, hmem'⟩ := hmem
            rw [List.mem_map] at hmem'; obtain ⟨s, hs, hs_eq⟩ := hmem'
            have hok := List.all_eq_true.mp (hhigh_all ch hch) s hs
            rw [← hs_eq]
            exact linEval_bank_get_of_checkBankStep hguards (fun j hj ↦ ih j (by omega) (by omega)) hok
  have hbank_all : ∀ idx, linEval (extR r) (extC (cubicCoeffs P)) (Chart1.bank.get idx) = 0 := by
    intro idx
    by_cases hlt : idx < 8274
    · exact hbank_lt idx hlt
    · have hge : ∀ j, j ≥ 8274 → Chart1.bank.get j = [] := by
        intro j hj
        unfold NodeBank.get Chart1.bank
        by_cases hsh : j >>> 9 < 17
        · have h16 : j >>> 9 = 16 := by omega
          have hand : j &&& 511 = j % 512 := by
            rw [show (511 : ℕ) = 2 ^ 9 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
          have hslot : j &&& 511 ≥ 82 := by
            have : (j >>> 9) * 512 + (j &&& 511) = j := by rw [Nat.shiftRight_eq_div_pow, hand]; omega
            omega
          have hslot_lt : j &&& 511 < 512 := by rw [hand]; exact Nat.mod_lt _ (by decide)
          rw [h16]
          have hall_empty : ∀ s : Fin 512, s.val ≥ 82 →
              RowTrie.get shardDepth Chart1.shard16 s.val = [] := by decide +kernel
          exact hall_empty ⟨j &&& 511, hslot_lt⟩ hslot
        · have hnone : [Chart1.shard0, Chart1.shard1, Chart1.shard2, Chart1.shard3, Chart1.shard4,
              Chart1.shard5, Chart1.shard6, Chart1.shard7, Chart1.shard8, Chart1.shard9,
              Chart1.shard10, Chart1.shard11, Chart1.shard12, Chart1.shard13, Chart1.shard14,
              Chart1.shard15, Chart1.shard16].getD (j >>> 9) .empty = .empty := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
          rw [hnone]; rfl
      rw [hge idx (by omega)]; rfl
  have hz := eq_zero_of_checkTriangular hguards hbank_all Chart1.tri_ok
  rw [homogSqPart_three_eq_sum_triples]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk : cubicCoeffs P k = 0 := by simpa [extC, k.isLt] using hz k
  rw [hk, map_zero, zero_mul]

/-- Coordinate-reversal transfer for `homogSqPart 3` directly from `consecDefect`. -/
private theorem deg3_of_rev_defect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {P : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 3 P) e face = 0)
    (hrev : ∀ P' : MvPolynomial (Vertex 4) K,
      (∀ (e : Fin 26 → K) (face : Fin 4), consecDefect (r ∘ Fin.rev) (homogSqPart 3 P') e face = 0) →
      homogSqPart 3 P' = 0) :
    homogSqPart 3 P = 0 := by
  let eV : Vertex 4 ≃ Vertex 4 := ⟨revV4, revV4, revV4_revV4, revV4_revV4⟩
  let P' : MvPolynomial (Vertex 4) K := MvPolynomial.rename eV P
  have hhom_ren : homogSqPart 3 P' = MvPolynomial.rename eV (homogSqPart 3 P) := by
    classical
    unfold homogSqPart; rw [map_sum]
    refine Finset.sum_bij (fun S _ ↦ S.map eV.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
    · intro S1 _ S2 _ h; ext u; have := congrArg (eV u ∈ ·) h; simpa [Finset.mem_map] using this
    · intro T hT; refine ⟨T.map eV.symm.toEmbedding, ?_, ?_⟩
      · rw [Finset.mem_powersetCard] at hT ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
      · ext u; simp [eV]
    · intro S _; rw [map_mul, rename_C, map_prod]; congr 1
      · have hcoeff : P'.coeff (sqExp S) = P.coeff (sqExp (S.map eV.toEmbedding)) := by
          have hsq : sqExp S = Finsupp.mapDomain eV (sqExp (S.map eV.toEmbedding)) := by
            ext u
            have h1 := Finsupp.mapDomain_apply_of_injective eV.injective (sqExp (S.map eV.toEmbedding)) (eV u)
            rw [show eV (eV u) = u from revV4_revV4 u] at h1
            rw [h1, sqExp_apply, sqExp_apply]; simp [eV]
          rw [hsq, MvPolynomial.coeff_rename_mapDomain _ eV.injective]
        exact congrArg C hcoeff
      · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun u _ ↦ by simp [eV]
  let rev32 (w : Fin 32) : Fin 32 := vtx5Bit (fun j : Fin 5 ↦ vtx5 w j.rev)
  have hrev32_invol : ∀ w : Fin 32, rev32 (rev32 w) = w := by decide +kernel
  have hrev32_insertBit : ∀ (v : Fin 16) (i : Fin 5) (b : Bool),
      rev32 (insertBit v i b) = insertBit (revBit v) i.rev b := by decide +kernel
  have hrev32_init : ∀ a : Fin 26, (initIdxOpt (rev32 (initBit a))).isSome = true := by decide +kernel
  let revInit (a : Fin 26) : Fin 26 :=
    match initIdxOpt (rev32 (initBit a)) with | some b => b | none => 0
  have hrevInit_spec : ∀ a : Fin 26, initBit (revInit a) = rev32 (initBit a) := fun a ↦ by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hrev32_init a)
    have h1 : revInit a = b := by simp [revInit, hb]
    rw [h1, (initIdxOpt_some_iff _ _).mp hb]
  have hseg_comp_rev : ∀ v : Fin 16, segreGrad (r ∘ Fin.rev) v = segreGrad r (revBit v) := fun v ↦ by
    unfold segreGrad
    refine Fintype.prod_equiv ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ _ _ fun j ↦ ?_
    have hv : vtx (revBit v) j.rev = vtx v j := by revert v j; decide +kernel
    simp [hv]
  have hdef' : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect (r ∘ Fin.rev) (homogSqPart 3 P') e face = 0 := by
    intro e face
    let eRev : Fin 26 → K := fun a ↦ e (revInit a)
    have hupper4 : ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v 4 true) = 0 := by
      have hlin_consec : ∀ (x : Fin 32 → K) (f : Fin 4),
          (∑ v : Fin 16, segreGrad r v * x (insertBit v f.castSucc true)) -
          (∑ v : Fin 16, segreGrad r v * x (insertBit v f.succ true)) +
          r f * ((∑ v : Fin 16, segreGrad r v * x (insertBit v f.castSucc false)) -
                 (∑ v : Fin 16, segreGrad r v * x (insertBit v f.succ false))) = 0 := by
        intro x f
        have hrew : ∀ (i : Fin 5) (b : Bool),
            ∑ v : Fin 16, segreGrad r v * x (insertBit v i b) =
              ∑ w : Fin 32, (if vtx5 w i = b then segreGrad r (vtxBit (Fin.removeNth i (vtx5 w))) else 0) * x w := by
          intro i b; symm; simp_rw [ite_mul, zero_mul]; rw [← Finset.sum_filter]
          let emb : Fin 16 ↪ Fin 32 := ⟨fun v ↦ insertBit v i b, fun v1 v2 h ↦ by
            have h5 := congrArg vtx5 h
            have hv : ∀ v : Fin 16, Fin.removeNth i (vtx5 (insertBit v i b)) = vtx v := fun v ↦ by rw [vtx_insertBit_eq']; simp
            exact vtxEquiv.injective (show vtx v1 = vtx v2 by rw [← hv v1, ← hv v2, h5])⟩
          have hv5_inv : ∀ w : Fin 32, vtx5Bit (vtx5 w) = w := by decide +kernel
          have hv5_inj : Function.Injective vtx5 := Function.LeftInverse.injective hv5_inv
          have hdom : Finset.univ.filter (fun w : Fin 32 ↦ vtx5 w i = b) = Finset.univ.map emb := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
            constructor
            · intro hw; refine ⟨vtxBit (Fin.removeNth i (vtx5 w)), ?_⟩
              apply hv5_inj; change vtx5 (insertBit (vtxBit (Fin.removeNth i (vtx5 w))) i b) = vtx5 w
              rw [vtx_insertBit_eq', vtx_vtxBit]; ext j; by_cases hj : j = i
              · subst hj; simp [hw]
              · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
            · rintro ⟨v, rfl⟩; change vtx5 (insertBit v i b) i = b; rw [vtx_insertBit_eq']; simp
          rw [hdom, Finset.sum_map]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hv : Fin.removeNth i (vtx5 (insertBit v i b)) = vtx v := by rw [vtx_insertBit_eq']; simp
          change segreGrad r (vtxBit (Fin.removeNth i (vtx5 (insertBit v i b)))) * x (insertBit v i b) =
            segreGrad r v * x (insertBit v i b)
          rw [hv, vtxBit_vtx]
        rw [hrew f.castSucc true, hrew f.succ true, hrew f.castSucc false, hrew f.succ false]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        have hcoeff : (if vtx5 w f.castSucc = true then segreGrad r (vtxBit (Fin.removeNth f.castSucc (vtx5 w))) else 0) -
            (if vtx5 w f.succ = true then segreGrad r (vtxBit (Fin.removeNth f.succ (vtx5 w))) else 0) +
            r f * ((if vtx5 w f.castSucc = false then segreGrad r (vtxBit (Fin.removeNth f.castSucc (vtx5 w))) else 0) -
                   (if vtx5 w f.succ = false then segreGrad r (vtxBit (Fin.removeNth f.succ (vtx5 w))) else 0)) = 0 := by
          have hseg_rem : ∀ (i : Fin 5), segreGrad r (vtxBit (Fin.removeNth i (vtx5 w))) =
              ∏ j : Fin 4, if vtx5 w (i.succAbove j) = true then 1 else r j := fun i ↦ by
            unfold segreGrad; refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [vtx_vtxBit]; rfl
          rw [hseg_rem, hseg_rem]
          have hother : ∀ j : Fin 4, j ≠ f → f.castSucc.succAbove j = f.succ.succAbove j := by revert f; decide
          have hsplit : ∀ (i : Fin 5),
              (∏ j : Fin 4, if vtx5 w (i.succAbove j) = true then (1 : K) else r j) =
              (if vtx5 w (i.succAbove f) = true then 1 else r f) *
              ∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (i.succAbove j) = true then 1 else r j := fun i ↦
            (Finset.mul_prod_erase _ _ (Finset.mem_univ f)).symm
          rw [hsplit f.castSucc, hsplit f.succ]
          have hprod_eq :
              (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (f.castSucc.succAbove j) = true then (1 : K) else r j) =
              (∏ j ∈ (Finset.univ : Finset (Fin 4)).erase f, if vtx5 w (f.succ.succAbove j) = true then (1 : K) else r j) :=
            Finset.prod_congr rfl fun j hj ↦ by rw [hother j (Finset.ne_of_mem_erase hj)]
          rw [hprod_eq, show f.castSucc.succAbove f = f.succ by simp [Fin.succAbove],
              show f.succ.succAbove f = f.castSucc by simp [Fin.succAbove]]
          cases vtx5 w f.castSucc <;> cases vtx5 w f.succ <;> simp
        linear_combination x w * hcoeff
      have hst : ∀ f : Fin 4,
          ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v f.castSucc true) =
          ∑ v : Fin 16, segreGrad r v * linSolTorus r eRev (insertBit v f.succ true) := fun f ↦ by
        have hc := hlin_consec (linSolTorus r eRev) f
        rw [linSolTorus_lower_face r eRev f.castSucc, linSolTorus_lower_face r eRev f.succ] at hc
        linear_combination hc
      have h0 := linSolTorus_upper0_face r eRev
      exact (hst 3).symm.trans ((hst 2).symm.trans ((hst 1).symm.trans ((hst 0).symm.trans h0)))
    have hsol_rev : ∀ w : Fin 32, linSolTorus (r ∘ Fin.rev) e w = linSolTorus r eRev (rev32 w) := by
      have huniq := linSolTorus_unique (r := r ∘ Fin.rev) (x := fun w ↦ linSolTorus r eRev (rev32 w))
        (fun j ↦ by
          rw [← linSolTorus_lower_face r eRev j.rev]
          refine Fintype.sum_equiv ⟨revBit, revBit, revBit_revBit, revBit_revBit⟩ _ _ fun v ↦ ?_
          simp only [Equiv.coe_fn_mk, hrev32_insertBit, hseg_comp_rev])
        (by
          rw [← hupper4]
          refine Fintype.sum_equiv ⟨revBit, revBit, revBit_revBit, revBit_revBit⟩ _ _ fun v ↦ ?_
          simp only [Equiv.coe_fn_mk, hrev32_insertBit, hseg_comp_rev]; rfl)
      have he_eq : (fun a ↦ linSolTorus r eRev (rev32 (initBit a))) = e := by
        funext a; rw [← hrevInit_spec a, linSolTorus_init]; simp only [eRev]
        have hinv : revInit (revInit a) = a := by
          apply initBit_injective; rw [hrevInit_spec, hrevInit_spec, hrev32_invol]
        rw [hinv]
      rw [he_eq] at huniq; intro w; exact (congrFun huniq w).symm
    have heval_rev : ∀ (i : Fin 5) (b : Bool),
        eval (faceEval (linSolTorus (r ∘ Fin.rev) e) i b) (homogSqPart 3 P') =
        eval (faceEval (linSolTorus r eRev) i.rev b) (homogSqPart 3 P) := by
      intro i b; rw [hhom_ren, eval_rename]
      refine congrArg (fun fn ↦ eval fn (homogSqPart 3 P)) ?_
      funext v
      simp only [Function.comp_apply, faceEval, eV, Equiv.coe_fn_mk, hsol_rev, hrev32_insertBit]
      have hbit_all : ∀ u : Fin 16, revBit (vtxBit (revV4 (vtx u))) = u := by decide +kernel
      have hbit : revBit (vtxBit (revV4 v)) = vtxBit v := by
        conv_lhs => rw [← vtx_vtxBit v]; exact hbit_all (vtxBit v)
      rw [hbit]
    have h0 := hdef eRev face.rev
    unfold consecDefect at h0 ⊢; dsimp only at h0 ⊢
    rw [heval_rev, heval_rev, heval_rev, heval_rev]
    have hc1 : ∀ f : Fin 4, f.castSucc.rev = f.rev.succ := by decide
    have hc2 : ∀ f : Fin 4, f.succ.rev = f.rev.castSucc := by decide
    rw [hc1 face, hc2 face]; simp only [Function.comp_apply]; linear_combination -h0
  have hP'0 := hrev P' hdef'
  rw [hhom_ren] at hP'0
  exact MvPolynomial.rename_injective eV eV.injective (by simpa using hP'0)

theorem torus_deg3_eq_zero_of_consecDefect {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hnotSign : ∃ i : Fin 4, r i ≠ 1 ∧ r i ≠ -1)
    {P : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 3 P) e face = 0) :
    homogSqPart 3 P = 0 := by
  obtain ⟨i, hne1, hneneg1⟩ := hnotSign
  fin_cases i
  · exact deg3_eq_zero_of_chart0_defect hr hne1 hneneg1 hdef
  · exact deg3_eq_zero_of_chart1_defect hr hne1 hneneg1 hdef
  · refine deg3_of_rev_defect hdef fun P' hdef' ↦ ?_
    exact deg3_eq_zero_of_chart1_defect (fun j ↦ hr j.rev) (by simpa using hne1) (by simpa using hneneg1) hdef'
  · refine deg3_of_rev_defect hdef fun P' hdef' ↦ ?_
    exact deg3_eq_zero_of_chart0_defect (fun j ↦ hr j.rev) (by simpa using hne1) (by simpa using hneneg1) hdef'

/-! ## 3. Möbius low-degree cancellation & Master All-Degree Open-Torus Classification -/

/-- The linear Segre polynomial `∑ v : Vertex 4, segreGrad r (vtxBit v) * X v`. -/
noncomputable def linPolySegre {K : Type*} [CommRing K] (r : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  ∑ v : Vertex 4, C (segreGrad r (vtxBit v)) * X v

private theorem mobiusTransform_segre_low_degrees {K : Type*} [Field K]
    {r : Fin 4 → K} {P : MvPolynomial (Vertex 4) K} (t : K)
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : ∀ k : Fin 120, quadCoeffs P k = t * mobiusH r k) :
    eval 0 (mobiusTransform (-t) P) = 0 ∧
      (∀ v, eval 0 (pderiv v (mobiusTransform (-t) P)) = segreGrad r (vtxBit v)) ∧
      homogSqPart 2 (mobiusTransform (-t) P) = 0 := by
  have hP0 : P.coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero]; exact h0
  have hP1 : ∀ v : Vertex 4, P.coeff (sqExp ({v} : Finset (Vertex 4))) = segreGrad r (vtxBit v) := fun v ↦ by
    rw [← eval_zero_pderiv_eq_coeff_single]; exact hg v
  refine ⟨?_, ?_, ?_⟩
  · rw [eval_zero_eq_coeff_zero, show (0 : Vertex 4 →₀ ℕ) = sqExp ∅ by simp [sqExp],
        coeff_mobiusTransform_sqExp]
    simp [hP0]
  · intro v
    rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
    have hpow : ({v} : Finset (Vertex 4)).powerset = {∅, {v}} := by
      ext S; simp [Finset.subset_singleton_iff]
    rw [hpow, Finset.sum_pair (by simp), hP0, hP1 v]
    simp
  · rw [homogSqPart_two_eq_sum_pairs]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : quadCoeffs (mobiusTransform (-t) P) k = 0 := by
      unfold quadCoeffs
      rw [coeff_mobiusTransform_sqExp]
      set u := vtx (pairOf k).1
      set w := vtx (pairOf k).2
      have huw : u ≠ w := vtxEquiv.injective.ne (pairOf_ne k)
      have hpow : (pairFinset k).powerset = {∅, {u}, {w}, {u, w}} := by
        ext S; unfold pairFinset
        simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hS
          by_cases hu : u ∈ S <;> by_cases hw : w ∈ S
          · right; right; right; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hx ↦ by simpa using hS hx, by rintro (rfl | rfl) <;> assumption⟩
          · right; left; ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx ↦ (by simpa using hS hx : x = u ∨ x = w).resolve_right (fun h ↦ hw (h ▸ hx)),
                   fun hx ↦ hx ▸ hu⟩
          · right; right; left; ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx ↦ (by simpa using hS hx : x = u ∨ x = w).resolve_left (fun h ↦ hu (h ▸ hx)),
                   fun hx ↦ hx ▸ hw⟩
          · left; ext x; simp only [Finset.notMem_empty, iff_false]
            intro hx; rcases (by simpa using hS hx : x = u ∨ x = w) with rfl | rfl <;> contradiction
        · rintro (rfl | rfl | rfl | rfl) <;> intro x hx <;> simp_all [u, w]
      have hcard2 : (pairFinset k).card = 2 := pairFinset_card k
      have hne1 : (∅ : Finset (Vertex 4)) ∉ ({({u}), ({w}), ({u, w})} : Finset (Finset (Vertex 4))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Finset.empty_ne_singleton u, Finset.empty_ne_singleton w, fun h ↦ by
          have := congrArg (u ∈ ·) h; simp at this⟩
      have hne2 : ({u} : Finset (Vertex 4)) ∉ ({({w}), ({u, w})} : Finset (Finset (Vertex 4))) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ huw (by simpa using congrArg (u ∈ ·) h),
               fun h ↦ huw.symm (by simpa using congrArg (w ∈ ·) h)⟩
      have hne3 : ({w} : Finset (Vertex 4)) ∉ ({({u, w})} : Finset (Finset (Vertex 4))) := by
        simp only [Finset.mem_singleton]
        exact fun h ↦ huw (by simpa using congrArg (u ∈ ·) h)
      rw [hpow, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3, Finset.sum_singleton]
      rw [hP0, hP1 u, hP1 w]
      have h2k : P.coeff (sqExp {u, w}) = t * mobiusH r k := h2 k
      rw [h2k, hcard2, Finset.card_singleton, Finset.card_singleton, Finset.card_pair huw]
      simp only [mobiusH, u, w, vtxBit_vtx]
      ring
    rw [hk0, map_zero, zero_mul, zero_mul]

/-- **Master All-Degree Open-Torus Classification Theorem:**
Over any field `K` of characteristic zero and at EVERY Segre gradient `r ∈ (Kˣ)⁴ \ {±1}⁴`,
every multiaffine `Consistent5` polynomial `P` with `P(0) = 0` and `∇P(0) = segreGrad r`
is a common Möbius transform `mobiusTransform t (linPolySegre r)`! -/
theorem open_torus_all_degree_classification {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hnotSign : ∃ i : Fin 4, r i ≠ 1 ∧ r i ≠ -1)
    (P : MvPolynomial (Vertex 4) K)
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc5 : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v)) :
    ∃ t : K, P = mobiusTransform t (linPolySegre r) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
    exact one_ne_zero
  have hfcP : HasFormalCompletion P := fun a ha ↦
    PolynomialSource.exists_series_completion hP hc5 h0 hreg a ha
  -- Step 1: Degree 2 -> Möbius normal form `∃ t, quadCoeffs P = t • mobiusH r`
  have hnotAllMinus : ∃ i : Fin 4, r i ≠ -1 :=
    let ⟨i, _, hne⟩ := hnotSign; ⟨i, hne⟩
  have hdef2 : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r (homogSqPart 2 P) e face = 0 :=
    fun e face ↦ consecDefect_eq_zero_of_hasFormalCompletion (by omega) hP hfcP h0 hg
      (fun k hk1 hk2 ↦ by omega) e face
  obtain ⟨t, ht⟩ := torus_deg2_exists_mobius hr hnotAllMinus hdef2
  -- Step 2: Apply `mobiusTransform (-t)` to cancel degree 2 while preserving `HasFormalCompletion`!
  set P' := mobiusTransform (-t) P
  have hP'_ma : ∀ v, P'.degreeOf v ≤ 1 := degreeOf_mobiusTransform_le_one (-t) P
  have hfcP' : HasFormalCompletion P' := fun b hb ↦ exists_series_completion_mobius hP (-t) hfcP b hb
  obtain ⟨hP'0, hP'g, hP'2⟩ := mobiusTransform_segre_low_degrees t h0 hg ht
  -- Step 3: Degree 3 vanishes via `TorusDeg3.Chart0/Chart1` + `Fin.rev`!
  have hP'3 : homogSqPart 3 P' = 0 := by
    refine torus_deg3_eq_zero_of_consecDefect hr hnotSign fun e face ↦ ?_
    exact consecDefect_eq_zero_of_hasFormalCompletion (by omega) hP'_ma hfcP' hP'0 hP'g
      (fun k hk1 hk2 ↦ by
        have hk2' : k = 2 := by omega
        subst hk2'
        exact hP'2) e face
  -- Step 4: Degree 4 vanishes via `TorusDeg4Main.torus_deg4_eq_zero`!
  have hP'4 : homogSqPart 4 P' = 0 := by
    refine torus_deg4_eq_zero hr (homogSqPart_homogSqPart 4 P') fun e face ↦ ?_
    exact consecDefect_eq_zero_of_hasFormalCompletion (by omega) hP'_ma hfcP' hP'0 hP'g
      (fun k hk1 hk2 ↦ by
        have hk23 : k = 2 ∨ k = 3 := by omega
        rcases hk23 with rfl | rfl
        · exact hP'2
        · exact hP'3) e face
  -- Step 5: All degrees `d ≥ 5` vanish by strong induction via `TorusHighDeg.torus_high_deg_injective`!
  have hP'_ge2 : ∀ d : ℕ, 2 ≤ d → homogSqPart d P' = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro hd
      by_cases h2 : d = 2
      · subst h2; exact hP'2
      · by_cases h3 : d = 3
        · subst h3; exact hP'3
        · by_cases h4 : d = 4
          · subst h4; exact hP'4
          · have hd5 : 5 ≤ d := by omega
            refine torus_high_deg_injective hr hd5 (homogSqPart_homogSqPart d P') fun e face ↦ ?_
            exact consecDefect_eq_zero_of_hasFormalCompletion (by omega) hP'_ma hfcP' hP'0 hP'g
              (fun k hk1 hk2 ↦ ih k hk2 hk1) e face
  -- Step 6: Reassemble `P' = linPolySegre r`, then invert `mobiusTransform (-t)`!
  have hP'_eq : P' = linPolySegre r := by
    rw [← sum_homogSqPart_of_multiaffine hP'_ma, show Fintype.card (Vertex 4) = 16 by decide]
    rw [Finset.sum_eq_single 1]
    · rw [homogSqPart_one_deg]; unfold linPolySegre
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hP'g v]
    · intro d _ hne
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · rw [homogSqPart_zero_deg, hP'0, map_zero]
      · exact hP'_ge2 d (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  refine ⟨t, ?_⟩
  have hcomp := mobiusTransform_comp t (-t) P
  rw [add_neg_cancel, mobiusTransform_zero hP] at hcomp
  rw [← hcomp]
  exact congrArg (mobiusTransform t) hP'_eq

/-! ## 4. Elementary E1-Edge Exclusion for `mobiusTransform t (linPolySegre r)` -/

/-- Edge potential along direction 0:
`φ_{r₀, t}(a, b) = (r₀ a + b + (r₀ + 1) t a b) / ((1 + t a)(1 + t b))`. -/
noncomputable def pairPhiSegre {K : Type*} [Field K] (r0 t : K) : RatFun2 K :=
  ⟨C r0 * X 0 + X 1 + C ((r0 + 1) * t) * X 0 * X 1,
   (1 + C t * X 0) * (1 + C t * X 1)⟩

/-- Product of all 16 Möbius denominators `h_t(X) = ∏_{v : Vertex 4} (1 + t X_v)`. -/
noncomputable def pairHSegre {K : Type*} [CommRing K] (t : K) : MvPolynomial (Vertex 4) K :=
  ∏ v : Vertex 4, (1 + C t * X v)

/-- 3-cube linear Segre polynomial along directions `1, 2, 3`. -/
noncomputable def linPolySegre3 {K : Type*} [CommRing K] (r : Fin 4 → K) : MvPolynomial (Vertex 3) K :=
  ∑ w : Vertex 3, C (∏ j : Fin 3, if w j then 1 else r j.succ) * X w

private theorem eval_pairHSegre {K : Type*} [CommRing K] (t : K) (f : Vertex 4 → K) :
    eval f (pairHSegre t) = ∏ v : Vertex 4, (1 + t * f v) := by
  simp [pairHSegre, map_prod]

private theorem eval_pairHSegre_zero {K : Type*} [CommRing K] (t : K) :
    eval 0 (pairHSegre t) = 1 := by
  rw [eval_pairHSegre]; simp

private theorem degreeOf_linPolySegre_le_one {K : Type*} [CommRing K] (r : Fin 4 → K) (v : Vertex 4) :
    (linPolySegre r).degreeOf v ≤ 1 := by
  unfold linPolySegre
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_X_le_one u v)

private theorem eval_mobiusTransform_linPolySegre_zero {K : Type*} [Field K] (r : Fin 4 → K) (t : K) :
    eval 0 (mobiusTransform t (linPolySegre r)) = 0 := by
  rw [eval_mobiusTransform t (degreeOf_linPolySegre_le_one r) 0 (fun _ ↦ by simp)]
  simp [linPolySegre]

private theorem eval_pderiv_mobiusTransform_linPolySegre_zero {K : Type*} [Field K]
    (r : Fin 4 → K) (t : K) (v : Vertex 4) :
    eval 0 (pderiv v (mobiusTransform t (linPolySegre r))) = segreGrad r (vtxBit v) := by
  rw [eval_zero_pderiv_eq_coeff_single, coeff_mobiusTransform_sqExp]
  have hpow : ({v} : Finset (Vertex 4)).powerset = {∅, {v}} := by
    ext S; simp [Finset.subset_singleton_iff]
  have hL0 : (linPolySegre r).coeff (sqExp (∅ : Finset (Vertex 4))) = 0 := by
    rw [show sqExp (∅ : Finset (Vertex 4)) = 0 by simp [sqExp], ← eval_zero_eq_coeff_zero]
    simp [linPolySegre]
  have hL1 : (linPolySegre r).coeff (sqExp ({v} : Finset (Vertex 4))) = segreGrad r (vtxBit v) := by
    rw [← eval_zero_pderiv_eq_coeff_single]
    unfold linPolySegre
    simp only [map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
    rw [Finset.sum_eq_single v]
    · simp
    · intro u _ huv; simp [Pi.single_eq_of_ne huv]
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [hpow, Finset.sum_pair (by simp), hL0, hL1]; simp

/-- Elementary exact direction-0 edge-pairing identity for `mobiusTransform t (linPolySegre r)`. -/
theorem eval_mobiusTransform_linPolySegre_eq_pairing {K : Type*} [Field K]
    (r : Fin 4 → K) (t : K) (f : Vertex 4 → K) (hh : eval f (pairHSegre t) ≠ 0) :
    eval f (mobiusTransform t (linPolySegre r)) =
      eval f (pairHSegre t) *
        eval (fun w ↦ (pairPhiSegre (r 0) t).eval (f (Fin.insertNth 0 false w))
          (f (Fin.insertNth 0 true w))) (linPolySegre3 r) := by
  have hne : ∀ v : Vertex 4, 1 + t * f v ≠ 0 := by
    rw [eval_pairHSegre, Finset.prod_ne_zero_iff] at hh
    exact fun v ↦ hh v (Finset.mem_univ v)
  rw [eval_mobiusTransform t (degreeOf_linPolySegre_le_one r) f hne, ← eval_pairHSegre]
  congr 1
  unfold linPolySegre linPolySegre3
  simp only [map_sum, map_mul, eval_C, eval_X]
  let e : Bool × Vertex 3 ≃ Vertex 4 :=
    { toFun := fun p ↦ Fin.insertNth 0 p.1 p.2
      invFun := fun v ↦ (v 0, Fin.removeNth 0 v)
      left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
      right_inv := fun v ↦ by simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hseg_split : ∀ (b : Bool),
      segreGrad r (vtxBit (Fin.insertNth 0 b w)) =
        (if b then 1 else r 0) * ∏ j : Fin 3, if w j then 1 else r j.succ := fun b ↦ by
    unfold segreGrad
    rw [Fin.prod_univ_succ]
    simp only [vtx_vtxBit, Fin.insertNth_apply_same, ← Fin.succAbove_zero, Fin.insertNth_apply_succAbove]
  simp only [e, Equiv.coe_fn_mk, hseg_split, ite_true, Bool.false_eq_true, ite_false, one_mul]
  set a := f (Fin.insertNth 0 false w)
  set b := f (Fin.insertNth 0 true w)
  have ha : 1 + t * a ≠ 0 := hne (Fin.insertNth 0 false w)
  have hb : 1 + t * b ≠ 0 := hne (Fin.insertNth 0 true w)
  have ha' : 1 + a * t ≠ 0 := by rwa [mul_comm]
  have hb' : 1 + b * t ≠ 0 := by rwa [mul_comm]
  have hphi : (pairPhiSegre (r 0) t).eval a b = (r 0 * a + b + (r 0 + 1) * t * a * b) / ((1 + t * a) * (1 + t * b)) := by
    simp [pairPhiSegre, RatFun2.eval]
  rw [hphi]
  field_simp [ha, hb, ha', hb']
  ring

private theorem localPoleFree_one_segre {K : Type*} [Field K] (b : Bool) (f : Vertex 4 → K) :
    LocalPoleFree (1 : MobPair K) b f := fun v ↦ by
  have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by unfold component; split_ifs <;> rfl
  simp [NonPole, hc]

private theorem actSystem_one_segre {K : Type*} [Field K] (Q : (Vertex 4 → K) → K)
    (b : Bool) (f : Vertex 4 → K) :
    actSystem (1 : MobPair K) (autonomous Q) b f ↔ Q f = 0 := by
  have : (fun v ↦ mob (component (1 : MobPair K) (vertexParity b v))⁻¹ (f v)) = f := by
    funext v
    have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by unfold component; split_ifs <;> rfl
    simp [hc, mob]
  simp only [actSystem, autonomous, this]

/-- Explicit direction-0 potential lift of `mobiusTransform t (linPolySegre r)`. -/
theorem potentialLift_mobius_linPolySegre {K : Type*} [Field K] [CharZero K]
    (r : Fin 4 → K) (t : K) (hirr : Irreducible (mobiusTransform t (linPolySegre r))) :
    PotentialLift (polyFn (mobiusTransform t (linPolySegre r))) 0 1 false
      (fun _ ↦ pairPhiSegre (r 0) t) (fun z ↦ eval z (linPolySegre3 r) = 0) (pairHSegre t) := by
  have hgen : GenericIn {f | eval f (pairHSegre t) ≠ 0}
      (SolLocus (polyFn (mobiusTransform t (linPolySegre r))) 1 false) :=
    genericIn_of_irreducible_multiaffine hirr (degreeOf_mobiusTransform_le_one t (linPolySegre r) top4V)
      0 (eval_mobiusTransform_linPolySegre_zero r t)
      (by
        rw [eval_pderiv_mobiusTransform_linPolySegre_zero,
            show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
        exact one_ne_zero)
      (by rw [eval_pairHSegre_zero]; exact one_ne_zero)
  refine ⟨hgen, fun f hf ↦ ⟨localPoleFree_one_segre false f, fun w ↦ ?_, ?_⟩⟩
  · have hne : ∀ v : Vertex 4, 1 + t * f v ≠ 0 := by
      rw [eval_pairHSegre, Finset.prod_ne_zero_iff] at hf
      exact fun v ↦ hf v (Finset.mem_univ v)
    have ha := hne (Fin.insertNth 0 false w)
    have hb := hne (Fin.insertNth 0 true w)
    simpa [RatFun2.Defined, pairPhiSegre] using mul_ne_zero ha hb
  · rw [actSystem_one_segre]
    change eval f (mobiusTransform t (linPolySegre r)) = 0 ↔ _
    rw [eval_mobiusTransform_linPolySegre_eq_pairing r t f hf, mul_eq_zero]
    simp [hf]

/-- Every irreducible Möbius transform of `linPolySegre r` fails `E1Edge`. -/
theorem not_e1Edge_of_mobius_linPolySegre {K : Type*} [Field K] [CharZero K]
    (r : Fin 4 → K) (t : K) (hirr : Irreducible (mobiusTransform t (linPolySegre r))) :
    ¬ E1Edge (polyFn (mobiusTransform t (linPolySegre r))) :=
  fun h ↦ h _ _ _ _ _ _ (potentialLift_mobius_linPolySegre r t hirr)

/-! ## 5. Master BHCC Exclusion Across the Entire Open Segre Torus `(Kˣ)⁴ \ {±1}⁴` -/

private noncomputable def shiftEquivSegre {K : Type*} [Field K] (c : K) :
    MvPolynomial (Vertex 4) K ≃ₐ[K] MvPolynomial (Vertex 4) K :=
  AlgEquiv.ofAlgHom
    (aeval fun v ↦ X v + C c)
    (aeval fun v ↦ X v - C c)
    (by apply MvPolynomial.algHom_ext; intro v; simp)
    (by apply MvPolynomial.algHom_ext; intro v; simp)

private theorem shiftEquivSegre_eq_substitute {K : Type*} [Field K] (c : K)
    (P : MvPolynomial (Vertex 4) K) :
    shiftEquivSegre c P = AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ c) P := by
  have h : (shiftEquivSegre c : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K) =
      bind₁ (fun v ↦ C 1 * X v + C c) := by
    apply MvPolynomial.algHom_ext; intro v; simp [shiftEquivSegre]
  exact AlgHom.congr_fun h P

private theorem eval_shiftEquivSegre {K : Type*} [Field K] (c : K) (f : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) :
    eval f (shiftEquivSegre c P) = eval (fun v ↦ f v + c) P := by
  rw [shiftEquivSegre_eq_substitute, AffineCubeConjugacy.eval_substitute]; simp

private theorem pderiv_shiftEquivSegre {K : Type*} [Field K] (c : K) (v : Vertex 4)
    (P : MvPolynomial (Vertex 4) K) :
    pderiv v (shiftEquivSegre c P) = shiftEquivSegre c (pderiv v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shiftEquivSegre]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p u ih =>
    have hX : shiftEquivSegre c (X u) = X u + C c := by simp [shiftEquivSegre]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, map_add, map_mul, map_mul, hX, ih]
    simp only [map_add, pderiv_C, add_zero, pderiv_X]
    by_cases huv : u = v
    · subst huv; simp
    · simp [Pi.single_eq_of_ne huv]

private theorem degreeOf_shiftEquivSegre_le_one {K : Type*} [Field K] (c : K)
    {P : MvPolynomial (Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1) (v : Vertex 4) :
    (shiftEquivSegre c P).degreeOf v ≤ 1 := by
  classical
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hP]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  have hterm : shiftEquivSegre c (C (P.coeff (sqExp S)) * ∏ u ∈ S, X u) =
      ∑ T ∈ S.powerset, C (P.coeff (sqExp S) * c ^ (S.card - T.card)) * ∏ u ∈ T, X u := by
    rw [map_mul, map_prod]
    have hC : shiftEquivSegre c (C (P.coeff (sqExp S))) = C (P.coeff (sqExp S)) := by simp [shiftEquivSegre]
    have hX : ∀ u ∈ S, shiftEquivSegre c (X u) = X u + C c := fun u _ ↦ by simp [shiftEquivSegre]
    rw [hC, Finset.prod_congr rfl hX, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT), ← map_pow, map_mul]; ring
  rw [hterm]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one T v)

private def transGLSegre {K : Type*} [Field K] (c : K) : GL (Fin 2) K :=
  ⟨!![1, -c; 0, 1], !![1, c; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

private theorem nonPole_transGLSegre_inv {K : Type*} [Field K] (c y : K) :
    NonPole (transGLSegre c)⁻¹ y := by simp [NonPole, transGLSegre]

private theorem mob_transGLSegre_inv {K : Type*} [Field K] (c y : K) :
    mob (transGLSegre c)⁻¹ y = y + c := by simp [mob, transGLSegre]

/-- **Complete Open-Torus All-Degree BHCC Exclusion Theorem:**
Over any algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P` of ANY
total degree `d ≤ 16` admits a regular constant root `c` whose gradient is a nonzero multiple
`l * segreGrad r` for ANY `r ∈ (Kˣ)⁴ \ {±1}⁴`. -/
theorem not_isBHCCPoly_of_openTorus_constantRoot {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (P : MvPolynomial (Vertex 4) K)
    (c l : K) (hl : l ≠ 0)
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hnotSign : ∃ i : Fin 4, r i ≠ 1 ∧ r i ≠ -1)
    (hbhcc : IsBHCCPoly P)
    (hroot : polyFn P (fun _ ↦ c) = 0)
    (hgrad : ∀ v, eval (fun _ ↦ c) (pderiv v P) = l * segreGrad r (vtxBit v)) :
    False := by
  set P₀ : MvPolynomial (Vertex 4) K := C l⁻¹ * shiftEquivSegre c P
  have hP₀_eval : ∀ f : Vertex 4 → K, polyFn P₀ f = l⁻¹ * polyFn P (fun v ↦ f v + c) := fun f ↦ by
    simp [P₀, polyFn, eval_shiftEquivSegre]
  have hP₀_ma : ∀ v, P₀.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_C_mul_le _ _ _).trans (degreeOf_shiftEquivSegre_le_one c hbhcc.multiaffine v)
  have hP₀_cons : Consistent5 (polyFn P₀) := by
    obtain ⟨_, _, _, hc, _, _⟩ := hbhcc
    refine AffineCubeConjugacy.consistent5_of_face_affine (fun _ ↦ 1) (fun _ ↦ c) (fun _ _ ↦ l)
      (fun _ ↦ one_ne_zero) (fun _ _ ↦ hl) (fun i b f ↦ ?_) hc
    rw [hP₀_eval]
    simp only [one_mul, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]
  have hP₀_zero : eval 0 P₀ = 0 := by
    have h := hP₀_eval 0
    simp only [polyFn, Pi.zero_apply, zero_add] at h
    have hroot' : eval (fun _ ↦ c) P = 0 := hroot
    rw [h, hroot', mul_zero]
  have hP₀_grad : ∀ v, eval 0 (pderiv v P₀) = segreGrad r (vtxBit v) := by
    intro v
    simp only [P₀, Derivation.leibniz, pderiv_C, smul_eq_mul, mul_zero, add_zero,
      pderiv_shiftEquivSegre, map_mul, eval_C, eval_shiftEquivSegre, Pi.zero_apply, zero_add, hgrad v]
    rw [← mul_assoc, inv_mul_cancel₀ hl, one_mul]
  obtain ⟨t, hP₀_eq⟩ := open_torus_all_degree_classification hr hnotSign P₀ hP₀_ma hP₀_cons hP₀_zero hP₀_grad
  have hP₀_irr : Irreducible P₀ := by
    have hP_irr : Irreducible P := irreducible_of_absIrreducible_of_isAlgClosed hbhcc.1
    have hshift_irr : Irreducible (shiftEquivSegre c P) := hP_irr.map (shiftEquivSegre c).toMulEquiv
    have hunit : IsUnit (C l⁻¹ : MvPolynomial (Vertex 4) K) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hl)).map C
    exact (Associated.irreducible ⟨hunit.unit, mul_comm _ _⟩ hshift_irr)
  have hmob_irr : Irreducible (mobiusTransform t (linPolySegre r)) := hP₀_eq ▸ hP₀_irr
  have hlift := potentialLift_mobius_linPolySegre r t hmob_irr
  rw [← hP₀_eq] at hlift
  let γ : MobPair K := (transGLSegre c, transGLSegre c)
  have hpf : ∀ f : Vertex 4 → K, LocalPoleFree γ false f := fun f v ↦ by
    have hc : component γ (vertexParity false v) = transGLSegre c := by unfold component; split_ifs <;> rfl
    rw [hc]; exact nonPole_transGLSegre_inv c (f v)
  have hact : ∀ f : Vertex 4 → K,
      actSystem γ (autonomous (polyFn P)) false f ↔ polyFn P₀ f = 0 := by
    intro f
    have hpull : (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) = fun v ↦ f v + c := by
      funext v
      have hc : component γ (vertexParity false v) = transGLSegre c := by unfold component; split_ifs <;> rfl
      rw [hc, mob_transGLSegre_inv]
    change polyFn P (fun v ↦ mob (component γ (vertexParity false v))⁻¹ (f v)) = 0 ↔ _
    rw [hpull, hP₀_eval, mul_eq_zero, or_iff_right (inv_ne_zero hl)]
  have hsol : SolLocus (polyFn P) γ false = SolLocus (polyFn P₀) 1 false := by
    ext f; rw [solLocus_one]
    simp only [SolLocus, Set.mem_ofPred_eq, hpf, true_and, hact]
  have hliftP : PotentialLift (polyFn P) 0 γ false (fun _ ↦ pairPhiSegre (r 0) t)
      (fun z ↦ eval z (linPolySegre3 r) = 0) (pairHSegre t) := by
    refine ⟨hsol.symm ▸ hlift.1, fun f hf ↦ ?_⟩
    obtain ⟨_, hdef, hiff⟩ := hlift.2 f hf
    rw [actSystem_one_segre] at hiff
    exact ⟨hpf f, hdef, (hact f).trans hiff⟩
  exact hbhcc.e1Edge 0 γ false (fun _ ↦ pairPhiSegre (r 0) t)
    (fun z ↦ eval z (linPolySegre3 r) = 0) (pairHSegre t) hliftP

end IntegrableSystems.BHCC.ConstBgAllDeg
