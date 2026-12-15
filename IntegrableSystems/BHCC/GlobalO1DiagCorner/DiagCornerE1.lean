module

public import IntegrableSystems.BHCC.GlobalO1DiagCorner.PairDefs
public import IntegrableSystems.BHCC.AllMinusAllDeg.E1Exclusion
public import IntegrableSystems.BHCC.AllDegConstBg.PlusE1Exclusion
public import IntegrableSystems.BHCC.Spec

/-!
# E1-edge exclusion for arbitrary 5-level Möbius transforms `mobiusLevel c (QPlus κ)`

Generalizes `AllDegConstBg.PlusE1Exclusion` from constant Möbius parameter `t` to an arbitrary
5-level Möbius vector `c : Fin 5 → K`:
1. Exact `QuadExt K κ` edge-pairing identity along direction `0` with edge-dependent rational
   potentials `φ_w(a, b) = (a + b + (c |w| + c (|w|+1)) a b) / Δ_w(a, b)`.
2. `potentialLift_mobiusLevel_QPlus` and `not_e1Edge_of_mobiusLevel_QPlus`:
   EVERY irreducible `mobiusLevel c (QPlus κ)` fails `E1Edge` (covering `QPlus κ`, `Qκ κ`,
   the parity-product family `R_μ`, and the odd/even family `Q^odd + λ Q^even` simultaneously!).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg

/-! ## Edge-pairing identity for `mobiusLevel c (QPlus κ)` via `QuadExt K κ` -/

/-- Edge pairing denominator `Δ(t₀, t₁, κ; a, b) = 1 + t₀ a + t₁ b + (t₀ t₁ + κ) a b`. -/
def pairDeltaLevel {K : Type*} [CommRing K] (t₀ t₁ κ a b : K) : K :=
  1 + t₀ * a + t₁ * b + (t₀ * t₁ + κ) * a * b

/-- Edge-dependent rational potential `φ(t₀, t₁, κ; a, b) = (a + b + (t₀ + t₁) a b) / Δ`. -/
noncomputable def pairPhiLevel {K : Type*} [Field K] (t₀ t₁ κ : K) : RatFun2 K :=
  ⟨X 0 + X 1 + C (t₀ + t₁) * X 0 * X 1,
   1 + C t₀ * X 0 + C t₁ * X 1 + C (t₀ * t₁ + κ) * X 0 * X 1⟩

/-- Helper weight index in `Fin 5` for a 3-cube vertex `w : Vertex 3`. -/
def wt3Cast (w : Vertex 3) : Fin 5 :=
  ⟨weight w, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)) (by omega)⟩

/-- Helper weight+1 index in `Fin 5` for a 3-cube vertex `w : Vertex 3`. -/
def wt3Succ (w : Vertex 3) : Fin 5 :=
  ⟨weight w + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w))⟩

theorem wt4_insertNth_zero_false (w : Vertex 3) :
    wt4 (Fin.insertNth 0 false w) = wt3Cast w := by
  ext; simp only [wt4, wt3Cast]; revert w; decide

theorem wt4_insertNth_zero_true (w : Vertex 3) :
    wt4 (Fin.insertNth 0 true w) = wt3Succ w := by
  ext; simp only [wt4, wt3Succ]; revert w; decide

/-- Product of the eight edge denominators `h(X) = ∏_{w ∈ {0,1}³} Δ(c |w|, c (|w|+1), κ; X_{0w}, X_{1w})`. -/
noncomputable def pairHLevel {K : Type*} [CommRing K] (c : Fin 5 → K) (κ : K) :
    MvPolynomial (Cube.Vertex 4) K :=
  ∏ w : Cube.Vertex 3,
    (1 + C (c (wt3Cast w)) * X (Fin.insertNth 0 false w) +
         C (c (wt3Succ w)) * X (Fin.insertNth 0 true w) +
         C (c (wt3Cast w) * c (wt3Succ w) + κ) *
           X (Fin.insertNth 0 false w) * X (Fin.insertNth 0 true w))

theorem eval_pairHLevel {K : Type*} [CommRing K] (c : Fin 5 → K) (κ : K) (f : Cube.Vertex 4 → K) :
    eval f (pairHLevel c κ) =
      ∏ w : Cube.Vertex 3, pairDeltaLevel (c (wt3Cast w)) (c (wt3Succ w)) κ
        (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)) := by
  simp [pairHLevel, pairDeltaLevel, map_prod]

theorem eval_pairHLevel_zero {K : Type*} [CommRing K] (c : Fin 5 → K) (κ : K) :
    eval 0 (pairHLevel c κ) = 1 := by
  rw [eval_pairHLevel]
  simp [pairDeltaLevel]

private theorem coeff_QPlus_sqExp' {R : Type*} [CommRing R] (κ : R) (S : Finset (Cube.Vertex 4)) :
    (QPlus κ).coeff (sqExp S) =
      if S.card % 2 = 1 then κ ^ (S.card / 2) else 0 := by
  classical
  simp only [QPlus, coeff_sum, coeff_C_mul]
  have hterm : ∀ r ∈ Finset.range 8,
      κ ^ r * (elemSym (n := 4) (R := R) (2 * r + 1)).coeff (sqExp S) =
      if S.card = 2 * r + 1 then κ ^ r else 0 := by
    intro r _
    rw [coeff_elemSym_sqExp]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  have hle : S.card ≤ 16 := by
    calc S.card ≤ Fintype.card (Cube.Vertex 4) := Finset.card_le_univ S
      _ = 16 := by decide
  by_cases hodd : S.card % 2 = 1
  · rw [ite_eq_left hodd]
    have hr : S.card / 2 ∈ Finset.range 8 := by rw [Finset.mem_range]; omega
    rw [Finset.sum_eq_single (S.card / 2)]
    · rw [ite_eq_left (by omega)]
    · intro r _ hne; rw [ite_eq_right (by omega)]
    · intro h; exact absurd hr h
  · rw [ite_eq_right hodd]
    refine Finset.sum_eq_zero fun r _ ↦ by rw [ite_eq_right (by omega)]

private theorem prod_mobius_quadExt_eq_sum_gen {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (κ : R) (w f : α → R) :
    (∏ v : α, ((1 : QuadExt R κ) + (QuadExt.ofR (w v) + QuadExt.s) * QuadExt.ofR (f v))) =
      ∑ S : Finset α,
        (QuadExt.s (κ := κ)) ^ S.card *
          QuadExt.ofR ((∏ v ∈ S, f v) * ∏ v ∈ Sᶜ, (1 + w v * f v)) := by
  have hsplit : ∀ v : α,
      ((1 : QuadExt R κ) + (QuadExt.ofR (w v) + QuadExt.s) * QuadExt.ofR (f v)) =
        QuadExt.s * QuadExt.ofR (f v) + QuadExt.ofR (1 + w v * f v) := by
    intro v; apply QuadExt.ext <;> simp
  rw [Finset.prod_congr rfl fun v _ ↦ hsplit v, Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcompl : Finset.univ \ S = Sᶜ := by ext v; simp
  rw [hcompl, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod,
    mul_assoc, ← map_mul]

private theorem eval_mobius_sum_eq_prod_snd_gen {α R : Type*} [Fintype α] [DecidableEq α] [CommRing R]
    (κ : R) (w f : α → R) (coeffS : Finset α → R)
    (hcoeff : ∀ S : Finset α, coeffS S = if S.card % 2 = 1 then κ ^ (S.card / 2) else 0) :
    eval f (∑ S : Finset α,
        C (coeffS S) * (∏ v ∈ S, X v) * ∏ v ∈ Sᶜ, (1 + C (w v) * X v)) =
      (∏ v : α,
        (1 + (QuadExt.ofR (κ := κ) (w v) + QuadExt.s) * QuadExt.ofR (f v))).snd := by
  rw [prod_mobius_quadExt_eq_sum_gen, QuadExt.sum_snd, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  conv_lhs => simp only [map_mul, eval_C, map_prod, eval_X, map_add, map_one, hcoeff S]
  by_cases hodd : S.card % 2 = 1
  · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
    rw [ite_eq_left hodd]
    conv_rhs => rw [hcard, QuadExt.s_pow_odd]
    simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add]
    ring
  · have hcard : S.card = 2 * (S.card / 2) := by omega
    rw [ite_eq_right hodd, zero_mul, zero_mul]
    conv_rhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]

private theorem eval_mobiusLevel_QPlus_eq_prod_snd {R : Type*} [CommRing R]
    (c : Fin 5 → R) (κ : R) (f : Cube.Vertex 4 → R) :
    eval f (mobiusLevel c (QPlus κ)) =
      (∏ v : Cube.Vertex 4,
        (1 + (QuadExt.ofR (κ := κ) (c (wt4 v)) + QuadExt.s) * QuadExt.ofR (f v))).snd := by
  classical
  exact eval_mobius_sum_eq_prod_snd_gen κ (fun v ↦ c (wt4 v)) f
    (fun S ↦ (QPlus κ).coeff (sqExp S)) (fun S ↦ coeff_QPlus_sqExp' κ S)

private theorem prod_one_add_s_snd_QPlus3' {R : Type*} [CommRing R] (κ : R)
    (z : Cube.Vertex 3 → R) :
    (∏ w : Cube.Vertex 3, (1 + QuadExt.s (κ := κ) * QuadExt.ofR (z w))).snd =
      eval z (QPlus3 κ) := by
  classical
  have hprod :
      (∏ w : Cube.Vertex 3, ((1 : QuadExt R κ) + QuadExt.s * QuadExt.ofR (z w))) =
      ∑ S : Finset (Cube.Vertex 3),
        (QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ w ∈ S, z w) := by
    have hcomm : ∀ w : Cube.Vertex 3,
        ((1 : QuadExt R κ) + QuadExt.s * QuadExt.ofR (z w)) =
          QuadExt.s * QuadExt.ofR (z w) + 1 := fun w ↦ add_comm _ _
    rw [Finset.prod_congr rfl fun w _ ↦ hcomm w, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod]
  rw [hprod, QuadExt.sum_snd]
  have hterm : ∀ S : Finset (Cube.Vertex 3),
      ((QuadExt.s (κ := κ)) ^ S.card * QuadExt.ofR (∏ w ∈ S, z w)).snd =
        if S.card % 2 = 1 then κ ^ (S.card / 2) * ∏ w ∈ S, z w else 0 := by
    intro S
    by_cases hodd : S.card % 2 = 1
    · have hcard : S.card = 2 * (S.card / 2) + 1 := by omega
      rw [ite_eq_left hodd]
      conv_lhs => rw [hcard, QuadExt.s_pow_odd]
      simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, mul_zero, zero_add]
    · have hcard : S.card = 2 * (S.card / 2) := by omega
      rw [ite_eq_right hodd]
      conv_lhs => rw [hcard, QuadExt.s_pow_even, ← map_mul, QuadExt.ofR_snd]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
  unfold QPlus3 elemSym
  simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X, Finset.mul_sum]
  have hrhs : ∑ r ∈ Finset.range 4, ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard (2 * r + 1),
        κ ^ r * ∏ w ∈ S, z w =
      ∑ r ∈ Finset.range 4, ∑ S ∈ (Finset.univ : Finset (Cube.Vertex 3)).powersetCard (2 * r + 1),
        κ ^ (S.card / 2) * ∏ w ∈ S, z w := by
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun S hS ↦ ?_
    have hc : S.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hS).2
    rw [show S.card / 2 = r by omega]
  rw [hrhs, ← Finset.sum_biUnion]
  · rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun S _ ↦ S) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro S hS
      have hodd : S.card % 2 = 1 := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ 8 := by
        calc S.card ≤ Fintype.card (Cube.Vertex 3) := Finset.card_le_univ S
          _ = 8 := by decide
      refine Finset.mem_biUnion.mpr ⟨S.card / 2, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by omega⟩⟩
    · intro S hS
      obtain ⟨r, _, hrS⟩ := Finset.mem_biUnion.mp hS
      have hcard : S.card = 2 * r + 1 := (Finset.mem_powersetCard.mp hrS).2
      exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
    · intro S _; rfl
  · intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro S h1 h2
    have c1 := (Finset.mem_powersetCard.mp h1).2
    have c2 := (Finset.mem_powersetCard.mp h2).2
    omega

/-- Exact edge-pairing identity for `mobiusLevel c (QPlus κ)` on `pairHLevel c κ ≠ 0`. -/
theorem eval_mobiusLevel_QPlus_eq_pairing {K : Type*} [Field K] (c : Fin 5 → K) (κ : K)
    (f : Cube.Vertex 4 → K) (hh : eval f (pairHLevel c κ) ≠ 0) :
    eval f (mobiusLevel c (QPlus κ)) =
      eval f (pairHLevel c κ) *
        eval (fun w ↦ (pairPhiLevel (c (wt3Cast w)) (c (wt3Succ w)) κ).eval
          (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w))) (QPlus3 κ) := by
  rw [eval_mobiusLevel_QPlus_eq_prod_snd]
  have hΔ : ∀ w : Cube.Vertex 3,
      pairDeltaLevel (c (wt3Cast w)) (c (wt3Succ w)) κ
        (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)) ≠ 0 := by
    rw [eval_pairHLevel, Finset.prod_ne_zero_iff] at hh
    exact fun w ↦ hh w (Finset.mem_univ w)
  have hsplit : (∏ v : Cube.Vertex 4,
      ((1 : QuadExt K κ) + (QuadExt.ofR (c (wt4 v)) + QuadExt.s) * QuadExt.ofR (f v))) =
      ∏ w : Cube.Vertex 3,
        (((1 : QuadExt K κ) +
          (QuadExt.ofR (c (wt3Cast w)) + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 false w))) *
         ((1 : QuadExt K κ) +
          (QuadExt.ofR (c (wt3Succ w)) + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 true w)))) := by
    let e : Bool × Cube.Vertex 3 ≃ Cube.Vertex 4 :=
      { toFun := fun p ↦ Fin.insertNth 0 p.1 p.2
        invFun := fun v ↦ (v 0, Fin.removeNth 0 v)
        left_inv := fun ⟨b, w⟩ ↦ by ext <;> simp
        right_inv := fun v ↦ by simp }
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type, Fintype.prod_bool, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, wt4_insertNth_zero_false, wt4_insertNth_zero_true]
    exact mul_comm _ _
  have hpair : ∀ w : Cube.Vertex 3,
      (((1 : QuadExt K κ) +
        (QuadExt.ofR (c (wt3Cast w)) + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 false w))) *
       ((1 : QuadExt K κ) +
        (QuadExt.ofR (c (wt3Succ w)) + QuadExt.s) * QuadExt.ofR (f (Fin.insertNth 0 true w)))) =
      QuadExt.ofR (pairDeltaLevel (c (wt3Cast w)) (c (wt3Succ w)) κ
        (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w))) *
        (1 + QuadExt.s (κ := κ) *
          QuadExt.ofR ((pairPhiLevel (c (wt3Cast w)) (c (wt3Succ w)) κ).eval
            (f (Fin.insertNth 0 false w)) (f (Fin.insertNth 0 true w)))) := by
    intro w
    set t₀ := c (wt3Cast w)
    set t₁ := c (wt3Succ w)
    set a := f (Fin.insertNth 0 false w)
    set b := f (Fin.insertNth 0 true w)
    have hΔw : pairDeltaLevel t₀ t₁ κ a b ≠ 0 := hΔ w
    have hφ : (pairPhiLevel t₀ t₁ κ).eval a b = (a + b + (t₀ + t₁) * a * b) / pairDeltaLevel t₀ t₁ κ a b := by
      simp [pairPhiLevel, pairDeltaLevel, RatFun2.eval]
    rw [hφ]
    apply QuadExt.ext
    · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
        QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
        QuadExt.s_snd, pairDeltaLevel]
      ring
    · simp only [QuadExt.mul_fst, QuadExt.mul_snd, QuadExt.add_fst, QuadExt.add_snd,
        QuadExt.one_fst, QuadExt.one_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, QuadExt.s_fst,
        QuadExt.s_snd]
      field_simp
      ring
  rw [hsplit, Finset.prod_congr rfl fun w _ ↦ hpair w, Finset.prod_mul_distrib,
    ← map_prod, ← eval_pairHLevel]
  simp only [QuadExt.mul_snd, QuadExt.ofR_fst, QuadExt.ofR_snd, zero_mul, add_zero,
    prod_one_add_s_snd_QPlus3']

/-! ## E1-edge failure of `mobiusLevel c (QPlus κ)` -/

private theorem eval_mobiusLevel_QPlus_zero {K : Type*} [CommRing K] (c : Fin 5 → K) (κ : K) :
    eval 0 (mobiusLevel c (QPlus κ)) = 0 := by
  rw [eval_mobiusLevel_QPlus_eq_prod_snd]
  simp

private theorem eval_pderiv_mobiusLevel_QPlus_zero {K : Type*} [CommRing K]
    (c : Fin 5 → K) (κ : K) (v : Cube.Vertex 4) :
    eval 0 (pderiv v (mobiusLevel c (QPlus κ))) = 1 := by
  rw [mobiusLevel, eval_zero_pderiv_mobiusVec _ (by
    have h0 := homogSqPart_QPlus_zero (R := K) κ
    rw [homogSqPart_zero_deg] at h0
    exact MvPolynomial.C_injective (Vertex 4) K (h0.trans (map_zero C).symm))]
  have h1 := homogSqPart_QPlus_one (R := K) κ
  have hcoeff := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (sqExp ({v} : Finset (Vertex 4)))) h1
  rw [coeff_homogSqPart_sqExp, ite_eq_left (Finset.card_singleton v),
      ← eval_zero_pderiv_eq_coeff_single] at hcoeff
  rw [hcoeff, ← eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_linPolyPlus]

private theorem localPoleFree_one_level {K : Type*} [Field K] (b : Bool) (f : Cube.Vertex 4 → K) :
    LocalPoleFree (1 : MobPair K) b f := fun v ↦ by
  have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
    unfold component; split_ifs <;> rfl
  simp [NonPole, hc]

private theorem actSystem_one_level {K : Type*} [Field K] (Q : (Cube.Vertex 4 → K) → K)
    (b : Bool) (f : Cube.Vertex 4 → K) :
    actSystem (1 : MobPair K) (autonomous Q) b f ↔ Q f = 0 := by
  have : (fun v ↦ mob (component (1 : MobPair K) (vertexParity b v))⁻¹ (f v)) = f := by
    funext v
    have hc : component (1 : MobPair K) (vertexParity b v) = 1 := by
      unfold component; split_ifs <;> rfl
    simp [hc, mob]
  simp only [actSystem, autonomous, this]

/-- Explicit potential lift of `mobiusLevel c (QPlus κ)` along direction `0` with `γ = 1`. -/
theorem potentialLift_mobiusLevel_QPlus {K : Type*} [Field K] [CharZero K]
    (c : Fin 5 → K) (κ : K) (hirr : Irreducible (mobiusLevel c (QPlus κ))) :
    PotentialLift (polyFn (mobiusLevel c (QPlus κ))) 0 1 false
      (fun w ↦ pairPhiLevel (c (wt3Cast w)) (c (wt3Succ w)) κ)
      (fun z ↦ eval z (QPlus3 κ) = 0)
      (pairHLevel c κ) := by
  have hgen : GenericIn {f | eval f (pairHLevel c κ) ≠ 0}
      (SolLocus (polyFn (mobiusLevel c (QPlus κ))) 1 false) :=
    genericIn_of_irreducible_multiaffine hirr (degreeOf_mobiusLevel_le_one c (QPlus κ) top4V)
      0 (eval_mobiusLevel_QPlus_zero c κ)
      (by rw [eval_pderiv_mobiusLevel_QPlus_zero]; exact one_ne_zero)
      (by rw [eval_pairHLevel_zero]; exact one_ne_zero)
  refine ⟨hgen, fun f hf ↦ ⟨localPoleFree_one_level false f, fun w ↦ ?_, ?_⟩⟩
  · have hΔ := eval_pairHLevel c κ f ▸ hf
    rw [Finset.prod_ne_zero_iff] at hΔ
    have hw := hΔ w (Finset.mem_univ w)
    simpa [RatFun2.Defined, pairPhiLevel, pairDeltaLevel] using hw
  · rw [actSystem_one_level]
    change eval f (mobiusLevel c (QPlus κ)) = 0 ↔ _
    rw [eval_mobiusLevel_QPlus_eq_pairing c κ f hf, mul_eq_zero]
    simp [hf]

/-- **Universal E1-edge exclusion at `r = (1, 1, 1, 1)`:** every irreducible 5-level Möbius
transform `mobiusLevel c (QPlus κ)` fails `E1Edge`. -/
theorem not_e1Edge_of_mobiusLevel_QPlus {K : Type*} [Field K] [CharZero K]
    (c : Fin 5 → K) (κ : K) (hirr : Irreducible (mobiusLevel c (QPlus κ))) :
    ¬ E1Edge (polyFn (mobiusLevel c (QPlus κ))) :=
  fun h ↦ h _ _ _ _ _ _ (potentialLift_mobiusLevel_QPlus c κ hirr)

end IntegrableSystems.BHCC.GlobalO1DiagCorner
