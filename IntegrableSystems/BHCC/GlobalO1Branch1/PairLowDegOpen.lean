module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg2
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg4
public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg3Engine
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_3D
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_R0
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L0
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1P1
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_2D_L1M1
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_111t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_1m11t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_m1m11t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_tt11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_tt1m1
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_tt1t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_tt1mt
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_1t1t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_1t1mt
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_t11mt
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_tm11t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_tm11mt
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_m111t_A
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_m111t_B
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_t11t_A
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D3_1D_t11t_B

/-!
# Open Projective 3-Torus Degree-3 Rigidity & Complete Exclusion (`PairLowDegOpen`)

Proves unconditionally over every field `K` of characteristic zero:
1. `pair_deg3_eq_zero_of_open_torus`: for EVERY `r : Fin 4 → K` with `∀ i, r i ≠ 0` that is NOT a
   projective sign corner (`¬ (∀ i, r i = r 3 ∨ r i = -r 3)`), every homogeneous degree-3 pair
   `(Flo, Fup)` in `ker (pairConsecDefect r)` satisfies `Flo = 0 ∧ Fup = 0`.
2. `not_projSegrePair_of_open_torus`: over any algebraically closed field `K` of characteristic
   zero, NO `ProjSegrePairData K` lies on the open projective 3-torus `(p, q, s) ∈ (Kˣ)³ \ {±1}³`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.GlobalO1Branch1.Certs

private theorem vec4_rev' {K : Type*} (a b c d : K) :
    (![a, b, c, d] : Fin 4 → K) ∘ Fin.rev = ![d, c, b, a] := by
  funext i; fin_cases i <;> rfl

private theorem vec4_smul' {K : Type*} [Mul K] (s a b c d : K) :
    (fun i : Fin 4 ↦ s * (![a, b, c, d] : Fin 4 → K) i) = ![s * a, s * b, s * c, s * d] := by
  funext i; fin_cases i <;> rfl

private theorem deg3_of_rev {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (hrev : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 3 Flo' = Flo' → homogSqPart 3 Fup' = Fup' →
      (∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (r ∘ Fin.rev) Flo' Fup' e face = 0) →
      Flo' = 0 ∧ Fup' = 0) : Flo = 0 ∧ Fup = 0 := by
  obtain ⟨h0, h1⟩ := hrev (homogSqPart_rename_revV4 3 hLo) (homogSqPart_rename_revV4 3 hUp)
    (pairConsecDefect_rev hdef)
  have hid : revV4 ∘ revV4 = id := by funext v; exact revV4_revV4 v
  constructor
  · have h := congrArg (rename revV4) h0; rw [map_zero, rename_rename, hid, rename_id] at h; exact h
  · have h := congrArg (rename revV4) h1; rw [map_zero, rename_rename, hid, rename_id] at h; exact h

private theorem deg3_of_scale {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {c : K} (hc : c ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (hsc : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 3 Flo' = Flo' → homogSqPart 3 Fup' = Fup' →
      (∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (fun i ↦ c * r i) Flo' Fup' e face = 0) →
      Flo' = 0 ∧ Fup' = 0) : Flo = 0 ∧ Fup = 0 := by
  obtain ⟨hLo', hUp', hdef', hbackL, hbackU⟩ := pairConsecDefect_scale hc (by omega : 1 ≤ 3) hLo hUp hdef
  obtain ⟨h0, h1⟩ := hsc hLo' hUp' hdef'
  exact ⟨hbackL h0, hbackU h1⟩

/-- Helper: if `Flo = C cLo * e3Segre r` AND `rename anti4V Fup = C cUp' * e3Segre (fun i ↦ (r i)⁻¹)`,
and `r` is not a projective sign corner, then `Flo = 0 ∧ Fup = 0` via `e3Segre_pair_kill`! -/
private theorem deg3_kill_e3_both {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hopen : ¬ (∀ i : Fin 4, r i = r 3 ∨ r i = -r 3))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (hFlo_e3 : ∃ cLo : K, Flo = C cLo * e3Segre r)
    (hFup_e3 : ∃ cUp : K, rename anti4V Fup = C cUp * e3Segre (fun i ↦ (r i)⁻¹)) :
    Flo = 0 ∧ Fup = 0 := by
  obtain ⟨cLo, hFlo⟩ := hFlo_e3
  obtain ⟨cUp', hFup_anti⟩ := hFup_e3
  -- Convert `rename anti4V Fup = C cUp' * e3Segre (r⁻¹)` into `Fup = C cUp * e3Segre r`!
  let P : K := ∏ j : Fin 4, r j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hr j
  have hFup : ∃ cUp : K, Fup = C cUp * e3Segre r := by
    refine ⟨cUp' * P⁻¹ ^ 3, ?_⟩
    have hinv : ∀ v : Vertex 4, anti4V (anti4V v) = v := fun v ↦ by funext i; simp [anti4V]
    have hback : Fup = rename anti4V (C cUp' * e3Segre (fun i ↦ (r i)⁻¹)) := by
      rw [← hFup_anti, rename_rename]
      have hid : anti4V ∘ anti4V = id := funext hinv
      rw [hid, rename_id]; rfl
    rw [hback, map_mul, rename_C]
    have hre3 : rename anti4V (e3Segre (fun i ↦ (r i)⁻¹)) = C (P⁻¹ ^ 3) * e3Segre r := by
      classical
      unfold e3Segre
      rw [map_sum, Finset.mul_sum]
      have hsg : ∀ v : Vertex 4, segreGrad (fun i ↦ (r i)⁻¹) (vtxBit v) = P⁻¹ * segreGrad r (vtxBit (anti4V v)) := by
        intro v
        unfold segreGrad P
        have hmul : (∏ i : Fin 4, r i) * (∏ i : Fin 4, if vtx (vtxBit v) i = true then (1 : K) else (r i)⁻¹) =
            ∏ i : Fin 4, if vtx (vtxBit (anti4V v)) i = true then (1 : K) else r i := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp only [vtx_vtxBit, anti4V]
          cases v i <;> simp [mul_inv_cancel₀ (hr i)]
        rw [← hmul, ← mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hr i), one_mul]
      refine Finset.sum_bij (fun S _ ↦ S.image anti4V) ?_ ?_ ?_ ?_
      · intro S hS
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective _ anti4V_bijective.1).trans (Finset.mem_powersetCard.mp hS).2⟩
      · intro S1 _ S2 _ h; ext v
        have := congrArg (anti4V v ∈ ·) h
        simpa [Finset.mem_image, anti4V_bijective.1.eq_iff] using this
      · intro T hT
        refine ⟨T.image anti4V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          (Finset.card_image_of_injective _ anti4V_bijective.1).trans (Finset.mem_powersetCard.mp hT).2⟩, ?_⟩
        ext v; simp only [Finset.mem_image]
        exact ⟨fun ⟨u, ⟨w, hw, hu⟩, hv⟩ ↦ by rw [← hv, ← hu, hinv]; exact hw,
               fun hv ↦ ⟨anti4V v, ⟨v, hv, rfl⟩, hinv v⟩⟩
      · intro S hS
        have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
        rw [map_mul, rename_C, map_prod (rename (R := K) anti4V),
          Finset.prod_image (fun a _ b _ h ↦ anti4V_bijective.1 h),
          Finset.prod_image (fun a _ b _ h ↦ anti4V_bijective.1 h)]
        simp_rw [rename_X, hsg]
        rw [Finset.prod_mul_distrib, Finset.prod_const, hcard, map_mul]
        ring
    rw [hre3, ← mul_assoc, ← map_mul]
  obtain ⟨cUp, hFup⟩ := hFup
  -- Scale by `(r 3)⁻¹` so `r' = ![p', q', s', 1]` and apply `e3Segre_pair_kill`!
  have hr3 : r 3 ≠ 0 := hr 3
  obtain ⟨_, _, hdef', hbackL, hbackU⟩ := pairConsecDefect_scale (inv_ne_zero hr3) (by omega : 1 ≤ 3) hLo hUp hdef
  have hdiag_e3 : ∀ (a : K),
      diagScale (fun v ↦ ((r 3)⁻¹)⁻¹ ^ weight v) (C a * e3Segre r) =
        C (a * (r 3) ^ 12) * e3Segre (fun i ↦ (r 3)⁻¹ * r i) := by
    intro a; classical
    have he3_eq : homogSqPart 3 (C a * e3Segre r) = C a * e3Segre r := by
      rw [homogSqPart_C_mul, homogSqPart_three_e3Segre]
    have hds := diagScale_homogSqPart 3 (fun v ↦ ((r 3)⁻¹)⁻¹ ^ weight v) (C a * e3Segre r)
    rw [he3_eq] at hds
    rw [hds]; unfold e3Segre
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hcard : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    have hcoeff : (C a * ∑ T ∈ (Finset.univ : Finset (Vertex 4)).powersetCard 3,
        C (∏ v ∈ T, segreGrad r (vtxBit v)) * ∏ v ∈ T, X v).coeff (sqExp S) =
        a * ∏ v ∈ S, segreGrad r (vtxBit v) := by
      rw [coeff_C_mul, coeff_sum, Finset.sum_eq_single S]
      · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
      · intro T _ hne; rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial,
          ite_eq_right (fun h ↦ hne (sqExp_injective h)), mul_zero]
      · intro hnot; exact absurd hS hnot
    rw [hcoeff]
    conv_rhs => rw [← mul_assoc, ← map_mul]
    congr 1; apply congrArg C
    have hsg_s : ∀ v : Vertex 4,
        segreGrad (fun i ↦ (r 3)⁻¹ * r i) (vtxBit v) = (r 3)⁻¹ ^ (4 - weight v) * segreGrad r (vtxBit v) := by
      intro v
      have h1 : ∀ u : Fin 16, (Finset.univ.filter fun i : Fin 4 ↦ vtx u i = false).card = 4 - weight (vtx u) := by
        decide +kernel
      unfold segreGrad
      have hsp : (Finset.univ : Finset (Fin 4)) =
          Finset.univ.filter (fun i ↦ vtx (vtxBit v) i = true) ∪
          Finset.univ.filter (fun i ↦ vtx (vtxBit v) i = false) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        cases vtx (vtxBit v) i <;> simp
      have hdj : Disjoint (Finset.univ.filter fun i : Fin 4 ↦ vtx (vtxBit v) i = true)
          (Finset.univ.filter fun i : Fin 4 ↦ vtx (vtxBit v) i = false) := by
        rw [Finset.disjoint_left]; intro i h1' h2'
        simp only [Finset.mem_filter] at h1' h2'; rw [h1'.2] at h2'; exact Bool.noConfusion h2'.2
      rw [hsp, Finset.prod_union hdj, Finset.prod_union hdj]
      have ht1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx (vtxBit v) i = true),
          (if vtx (vtxBit v) i = true then (1 : K) else (r 3)⁻¹ * r i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have ht2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx (vtxBit v) i = true),
          (if vtx (vtxBit v) i = true then (1 : K) else r i) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [ht1, ht2, one_mul, one_mul]
      have hf1 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx (vtxBit v) i = false),
          (if vtx (vtxBit v) i = true then (1 : K) else (r 3)⁻¹ * r i) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx (vtxBit v) i = false), ((r 3)⁻¹ * r i) :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      have hf2 : ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx (vtxBit v) i = false),
          (if vtx (vtxBit v) i = true then (1 : K) else r i) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ vtx (vtxBit v) i = false), r i :=
        Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
      rw [hf1, hf2, Finset.prod_mul_distrib, Finset.prod_const, h1 (vtxBit v), vtx_vtxBit]
    simp_rw [hsg_s, inv_inv]
    rw [Finset.prod_mul_distrib]
    have hpow : (∏ v ∈ S, r 3 ^ weight v) = r 3 ^ 12 * ∏ v ∈ S, (r 3)⁻¹ ^ (4 - weight v) := by
      have h12 : r 3 ^ 12 = ∏ _v ∈ S, r 3 ^ 4 := by
        rw [Finset.prod_const, hcard, ← pow_mul]
      rw [h12, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hw4 : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
      rw [inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hr3), ← pow_add, Nat.add_sub_of_le hw4]
    rw [hpow]; ring
  rw [hFlo, hFup, hdiag_e3 cLo, hdiag_e3 cUp, ← mul_assoc, ← map_mul] at hdef'
  have hr'_eq : (fun i : Fin 4 ↦ (r 3)⁻¹ * r i) = ![(r 3)⁻¹ * r 0, (r 3)⁻¹ * r 1, (r 3)⁻¹ * r 2, 1] := by
    funext i; fin_cases i <;> simp [inv_mul_cancel₀ hr3]
  rw [hr'_eq] at hdef'
  have hnot_sign : ¬ (((r 3)⁻¹ * r 0 = 1 ∨ (r 3)⁻¹ * r 0 = -1) ∧
      ((r 3)⁻¹ * r 1 = 1 ∨ (r 3)⁻¹ * r 1 = -1) ∧
      ((r 3)⁻¹ * r 2 = 1 ∨ (r 3)⁻¹ * r 2 = -1)) := by
    intro ⟨h0, h1, h2⟩; apply hopen; intro i
    fin_cases i
    · rcases h0 with h | h
      · exact Or.inl (by have := congrArg (r 3 * ·) h; field_simp [hr3] at this; exact this)
      · exact Or.inr (by have := congrArg (r 3 * ·) h; field_simp [hr3] at this; exact this)
    · rcases h1 with h | h
      · exact Or.inl (by have := congrArg (r 3 * ·) h; field_simp [hr3] at this; exact this)
      · exact Or.inr (by have := congrArg (r 3 * ·) h; field_simp [hr3] at this; exact this)
    · rcases h2 with h | h
      · exact Or.inl (by have := congrArg (r 3 * ·) h; field_simp [hr3] at this; exact this)
      · exact Or.inr (by have := congrArg (r 3 * ·) h; field_simp [hr3] at this; exact this)
    · exact Or.inl rfl
  obtain ⟨hcEq, hp2, hq2, hs2⟩ := e3Segre_pair_kill
    (mul_ne_zero (inv_ne_zero hr3) (hr 0))
    (mul_ne_zero (inv_ne_zero hr3) (hr 1))
    (mul_ne_zero (inv_ne_zero hr3) (hr 2))
    hdef'
  have hcU0 : ((r 3)⁻¹)⁻¹ ^ (3 - 1) * (cUp * r 3 ^ 12) = 0 := by
    by_contra hne
    apply hnot_sign
    have h0 := (mul_eq_zero.mp hp2).resolve_right hne
    have h1 := (mul_eq_zero.mp hq2).resolve_right hne
    have h2 := (mul_eq_zero.mp hs2).resolve_right hne
    have hsq : ∀ x : K, x ^ 2 - 1 = 0 → x = 1 ∨ x = -1 := fun x hx ↦ by
      have hf : (x - 1) * (x + 1) = 0 := by linear_combination hx
      rcases mul_eq_zero.mp hf with h | h
      · exact Or.inl (by linear_combination h)
      · exact Or.inr (by linear_combination h)
    exact ⟨hsq _ h0, hsq _ h1, hsq _ h2⟩
  have hcL0 : cLo * r 3 ^ 12 = 0 := hcEq.trans hcU0
  have hcL : cLo = 0 := (mul_eq_zero.mp hcL0).resolve_right (pow_ne_zero 12 hr3)
  have hcU : cUp = 0 := by
    have h1 := (mul_eq_zero.mp hcU0).resolve_left (pow_ne_zero _ (inv_ne_zero (inv_ne_zero hr3)))
    exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 12 hr3)
  rw [hcL, map_zero, zero_mul] at hFlo
  rw [hcU, map_zero, zero_mul] at hFup
  exact ⟨hFlo, hFup⟩

/-- Combined `(-1, 1, 1, t)` 1D chart (Chart A + Chart B, coprime extra guards `t - 2` and `2*t + 1`). -/
private theorem d3_1d_m111t {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![-1, 1, 1, t] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases h2 : t + (-2 : K) = 0
  · have h2t : (2 : K) * t + (1 : K) ≠ 0 := by
      intro h; have h5 : (5 : K) = 0 := by linear_combination h - 2 * h2
      norm_num at h5
    exact D3_1D_m111t_B.deg3_eq_zero ht ht (fun h ↦ ht1 (by linear_combination h))
      (fun h ↦ htm1 (by linear_combination h)) h2t hLo hUp hdef
  · exact D3_1D_m111t_A.deg3_eq_zero ht ht (fun h ↦ ht1 (by linear_combination h))
      (fun h ↦ htm1 (by linear_combination h)) h2 hLo hUp hdef

/-- Combined `(t, 1, 1, t)` 1D chart (Chart A + Chart B, verified pairwise coprime extra guards!). -/
private theorem d3_1d_t11t {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![t, 1, 1, t] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  have ht1' : t + (-1 : K) ≠ 0 := fun h ↦ ht1 (by linear_combination h)
  have htm1' : t + (1 : K) ≠ 0 := fun h ↦ htm1 (by linear_combination h)
  by_cases hA0 : (2 : K) * t ^ 2 + (-3 : K) * t + (2 : K) = 0
  · refine D3_1D_t11t_B.deg3_eq_zero ht ht ht1' htm1' ?_ ?_ ?_ ?_ ?_ ?_ ?_ hLo hUp hdef
    · intro h; have : (79 : K) = 0 := by linear_combination hA0 + (-2 * t - 11) * h
      norm_num at this
    · intro h; have : (37 : K) = 0 := by linear_combination (3 * t + 8) * hA0 + (-6 * t - 7) * h
      norm_num at this
    · intro h; have : (11 : K) = 0 := by linear_combination (4 * t + 3) * hA0 + (5 - 4 * t) * h
      norm_num at this
    · intro h; have : (946 : K) = 0 := by
        linear_combination (-83 * t ^ 3 - 7 * t ^ 2 - 377 * t + 1025) * hA0 + (166 * t - 69) * h
      norm_num at this
    · intro h; have : (30613 : K) = 0 := by
        linear_combination (1987 * t ^ 8 - 5951 * t ^ 7 + 5946 * t ^ 6 - 24830 * t ^ 5 + 22240 * t ^ 4 - 48988 * t ^ 3 + 3268 * t ^ 2 + 117434 * t + 53923) * hA0 + (5941 - 3974 * t) * h
      norm_num at this
    · intro h; have : (118033619 : K) = 0 := by
        linear_combination (392510 * t ^ 10 + 525604 * t ^ 9 + 2947211 * t ^ 8 + 3092156 * t ^ 7 - 8451076 * t ^ 6 - 17855429 * t ^ 5 - 17732038 * t ^ 4 + 48760087 * t ^ 3 + 94571912 * t ^ 2 + 90817213 * t + 57974653) * hA0 + (63161 - 392510 * t) * h
      norm_num at this
    · intro h; have : (23926639 : K) = 0 := by
        linear_combination (-1825417 * t ^ 10 + 2272313 * t ^ 9 - 499629 * t ^ 8 + 11781939 * t ^ 7 - 14465848 * t ^ 6 - 11577780 * t ^ 5 - 3351294 * t ^ 4 - 21278504 * t ^ 3 + 6510339 * t ^ 2 + 30265067 * t + 17372093) * hA0 + (331894 * t - 277373) * h
      norm_num at this
  · by_cases hA1 : t ^ 2 + (1 : K) = 0
    · refine D3_1D_t11t_B.deg3_eq_zero ht ht ht1' htm1' ?_ ?_ ?_ ?_ ?_ ?_ ?_ hLo hUp hdef
      · intro h; have : (50 : K) = 0 := by linear_combination hA1 + (-t - 7) * h
        norm_num at this
      · intro h; have : (4 : K) = 0 := by linear_combination hA1 - h
        norm_num at this
      · intro h; have : (2 : K) = 0 := by linear_combination (2 * t + 3) * hA1 + (-t - 1) * h
        norm_num at this
      · intro h; have : (100 : K) = 0 := by
          linear_combination (-4 * t ^ 3 + t ^ 2 - 13 * t + 52) * hA1 + (4 * t + 3) * h
        norm_num at this
      · intro h; have : (520 : K) = 0 := by
          linear_combination (-t ^ 8 + 11 * t ^ 7 - 27 * t ^ 6 + 35 * t ^ 5 - 97 * t ^ 4 + 97 * t ^ 3 - 187 * t ^ 2 - 155 * t + 416) * hA1 + (t - 8) * h
        norm_num at this
      · intro h; have : (15592 : K) = 0 := by
          linear_combination (20 * t ^ 10 - 86 * t ^ 9 + 110 * t ^ 8 - 493 * t ^ 7 - 544 * t ^ 6 + 2539 * t ^ 5 + 1361 * t ^ 4 + 391 * t ^ 3 - 13300 * t ^ 2 - 3239 * t + 14173) * hA1 + (43 - 10 * t) * h
        norm_num at this
      · intro h; have : (3152 : K) = 0 := by
          linear_combination (11 * t ^ 10 - 175 * t ^ 9 + 300 * t ^ 8 - 138 * t ^ 7 + 884 * t ^ 6 - 1758 * t ^ 5 - 618 * t ^ 4 + 2110 * t ^ 3 - 1647 * t ^ 2 - 1039 * t + 2606) * hA1 + (14 - t) * h
        norm_num at this
    · by_cases hA2 : t ^ 3 + (-3 : K) * t ^ 2 + (3 : K) * t + (-3 : K) = 0
      · refine D3_1D_t11t_B.deg3_eq_zero ht ht ht1' htm1' ?_ ?_ ?_ ?_ ?_ ?_ ?_ hLo hUp hdef
        · intro h; have : (214 : K) = 0 := by linear_combination hA2 + (-t ^ 2 - 4 * t - 31) * h
          norm_num at this
        · intro h; have : (6 : K) = 0 := by linear_combination (-t - 2) * hA2 + (t ^ 2 - t) * h
          norm_num at this
        · intro h; have : (106 : K) = 0 := by linear_combination (-34 * t - 27) * hA2 + (17 * t ^ 2 - 46 * t + 25) * h
          norm_num at this
        · intro h; have : (1210 : K) = 0 := by
            linear_combination (16 * t ^ 3 - 42 * t ^ 2 - 3 * t - 494) * hA2 + (-16 * t ^ 2 + 74 * t - 17) * h
          norm_num at this
        · intro h; have : (321208 : K) = 0 := by
            linear_combination (-2017 * t ^ 8 + 4566 * t ^ 7 - 1800 * t ^ 6 + 20702 * t ^ 5 - 6056 * t ^ 4 + 38692 * t ^ 3 + 42646 * t ^ 2 - 84824 * t - 106129) * hA2 + (2017 * t ^ 2 - 4566 * t - 217) * h
          norm_num at this
        · intro h; have : (695296284 : K) = 0 := by
            linear_combination (844690 * t ^ 10 + 115128 * t ^ 9 + 4398233 * t ^ 8 - 1184428 * t ^ 7 - 28818776 * t ^ 6 - 15936842 * t ^ 5 + 29565183 * t ^ 4 + 163380709 * t ^ 3 + 27135819 * t ^ 2 - 239658971 * t - 237795815) * hA2 + (-422345 * t ^ 2 + 1209471 * t - 548217) * h
          norm_num at this
        · intro h; have : (18497112 : K) = 0 := by
            linear_combination (-120164 * t ^ 10 + 620025 * t ^ 9 - 489998 * t ^ 8 + 372204 * t ^ 7 - 3824318 * t ^ 6 + 2746892 * t ^ 5 + 6328202 * t ^ 4 - 1405650 * t ^ 3 - 2035452 * t ^ 2 - 3218655 * t - 4876442) * hA2 + (10924 * t ^ 2 - 68283 * t + 99174) * h
          norm_num at this
      · exact D3_1D_t11t_A.deg3_eq_zero ht ht ht1' htm1' hA0 hA1 hA2 hLo hUp hdef

private theorem d3_2d_1a1b {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hopen : ¬ ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![1, a, 1, b] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inl h⟩
    have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inr h⟩
    exact D3_1D_111t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
      (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
  · by_cases ham1 : a = -1
    · subst ham1
      have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inl h⟩
      have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inr h⟩
      exact D3_1D_1m11t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
        (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
    · by_cases hb1 : b = 1
      · subst hb1
        refine deg3_of_rev hLo hUp hdef fun hL1 hU1 hd1 ↦ ?_
        rw [vec4_rev'] at hd1
        refine deg3_of_scale (inv_ne_zero ha) hL1 hU1 hd1 fun hL2 hU2 hd2 ↦ ?_
        rw [vec4_smul'] at hd2
        have hv : ![a⁻¹ * (1 : K), a⁻¹ * 1, a⁻¹ * a, a⁻¹ * 1] = ![a⁻¹, a⁻¹, 1, a⁻¹] := by
          funext i; fin_cases i <;> simp [inv_mul_cancel₀ ha]
        rw [hv] at hd2
        exact D3_1D_tt1t.deg3_eq_zero (inv_ne_zero ha) (inv_ne_zero ha)
          (fun h ↦ ha1 (by have := congrArg (a * ·) h; field_simp [ha] at this; linear_combination -this))
          (fun h ↦ ham1 (by have := congrArg (a * ·) h; field_simp [ha] at this; linear_combination this))
          hL2 hU2 hd2
      · by_cases hab : a = b
        · subst hab
          exact D3_1D_1t1t.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
            (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
        · by_cases hapb : a + b = 0
          · have hb_eq : b = -a := by linear_combination hapb
            subst hb_eq
            exact D3_1D_1t1mt.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
              (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
          · have hr : ∀ i : Fin 4, (![1, a, 1, b] : Fin 4 → K) i ≠ 0 := by
              intro i; fin_cases i <;> simp [ha, hb]
            have hopen' : ¬ (∀ i : Fin 4, (![1, a, 1, b] : Fin 4 → K) i = b ∨ (![1, a, 1, b] : Fin 4 → K) i = -b) := by
              intro hall
              have h0 := hall 0; have h1 := hall 1; simp at h0 h1
              rcases h0 with h0 | h0
              · exact hb1 h0.symm
              · rcases h1 with h1 | h1
                · exact ham1 (by linear_combination h1 + h0)
                · exact ha1 (by linear_combination h1 - h0)
            have hlo_e3 := D3_2D_R0.deg3_lo_eq_e3 ha hb ha1 ham1 hb1 hab hapb hLo hUp hdef
            have hup_e3 : ∃ cUp : K, rename anti4V Fup = C cUp * e3Segre (fun i ↦ ((![1, a, 1, b] : Fin 4 → K) i)⁻¹) := by
              have hanti := pairConsecDefect_anti hr hdef
              have hinv_eq : (fun i : Fin 4 ↦ ((![1, a, 1, b] : Fin 4 → K) i)⁻¹) = ![1, a⁻¹, 1, b⁻¹] := by
                funext i; fin_cases i <;> simp
              rw [hinv_eq] at hanti ⊢
              exact D3_2D_R0.deg3_lo_eq_e3 (inv_ne_zero ha) (inv_ne_zero hb)
                (fun h ↦ ha1 (by have := congrArg (a * ·) h; field_simp [ha] at this; exact this.symm))
                (fun h ↦ ham1 (by have := congrArg (a * ·) h; field_simp [ha] at this; linear_combination this))
                (fun h ↦ hb1 (by have := congrArg (b * ·) h; field_simp [hb] at this; exact this.symm))
                (fun h ↦ hab (inv_injective h))
                (fun h ↦ hapb (by have := congrArg (a * b * ·) h; field_simp [ha, hb] at this; linear_combination this))
                (homogSqPart_rename_anti4V 3 hUp) (homogSqPart_rename_anti4V 3 hLo) hanti
            exact deg3_kill_e3_both hr hopen' hLo hUp hdef hlo_e3 hup_e3

private theorem d3_2d_aa1b {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hopen : ¬ ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![a, a, 1, b] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inl h⟩
    have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inr h⟩
    exact D3_1D_111t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
      (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
  · by_cases ham1 : a = -1
    · subst ham1
      have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inl h⟩
      have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inr h⟩
      exact D3_1D_m1m11t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
        (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
    · by_cases hb1 : b = 1
      · subst hb1
        exact D3_1D_tt11.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
          (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
      · by_cases hbm1 : b = -1
        · subst hbm1
          exact D3_1D_tt1m1.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
            (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
        · by_cases hab : a = b
          · subst hab
            exact D3_1D_tt1t.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
              (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
          · by_cases hapb : a + b = 0
            · have hb_eq : b = -a := by linear_combination hapb
              subst hb_eq
              exact D3_1D_tt1mt.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
                (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
            · exact D3_2D_L0.deg3_eq_zero ha hb ha hb
                (fun h ↦ ha1 (by linear_combination h)) (fun h ↦ ham1 (by linear_combination h))
                (fun h ↦ hb1 (by linear_combination h)) (fun h ↦ hbm1 (by linear_combination h))
                (fun h ↦ hab (by linear_combination h)) hapb hLo hUp hdef

private theorem d3_2d_a11b {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hopen : ¬ ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![a, 1, 1, b] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inl h⟩
    have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inr h⟩
    exact D3_1D_111t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
      (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
  · by_cases ham1 : a = -1
    · subst ham1
      have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inl h⟩
      have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inr h⟩
      exact d3_1d_m111t hb hb1 hbm1 hLo hUp hdef
    · by_cases hb1 : b = 1
      · subst hb1
        refine deg3_of_rev hLo hUp hdef fun hL1 hU1 hd1 ↦ ?_
        rw [vec4_rev'] at hd1
        exact D3_1D_111t.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
          (fun h ↦ ham1 (by linear_combination h)) hL1 hU1 hd1
      · by_cases hbm1 : b = -1
        · subst hbm1
          refine deg3_of_rev hLo hUp hdef fun hL1 hU1 hd1 ↦ ?_
          rw [vec4_rev'] at hd1
          exact d3_1d_m111t ha ha1 ham1 hL1 hU1 hd1
        · by_cases hab : a = b
          · subst hab
            exact d3_1d_t11t ha ha1 ham1 hLo hUp hdef
          · by_cases hapb : a + b = 0
            · have hb_eq : b = -a := by linear_combination hapb
              subst hb_eq
              exact D3_1D_t11mt.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
                (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
            · exact D3_2D_L1P1.deg3_eq_zero ha hb ha hb
                (fun h ↦ ha1 (by linear_combination h)) (fun h ↦ ham1 (by linear_combination h))
                (fun h ↦ hb1 (by linear_combination h)) (fun h ↦ hbm1 (by linear_combination h))
                (fun h ↦ hab (by linear_combination h)) hapb hLo hUp hdef

private theorem d3_2d_am11b {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (hopen : ¬ ((a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1)))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![a, -1, 1, b] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases ha1 : a = 1
  · subst ha1
    have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inl h⟩
    have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inl rfl, Or.inr h⟩
    exact D3_1D_1m11t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
      (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
  · by_cases ham1 : a = -1
    · subst ham1
      have hb1 : b ≠ 1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inl h⟩
      have hbm1 : b ≠ -1 := fun h ↦ hopen ⟨Or.inr rfl, Or.inr h⟩
      exact D3_1D_m1m11t.deg3_eq_zero hb hb (fun h ↦ hb1 (by linear_combination h))
        (fun h ↦ hbm1 (by linear_combination h)) hLo hUp hdef
    · by_cases hb1 : b = 1
      · subst hb1
        refine deg3_of_rev hLo hUp hdef fun hL1 hU1 hd1 ↦ ?_
        rw [vec4_rev'] at hd1
        refine deg3_of_scale (c := (-1 : K)) (by norm_num) hL1 hU1 hd1 fun hL2 hU2 hd2 ↦ ?_
        rw [vec4_smul'] at hd2
        have hv : ![-1 * (1 : K), -1 * 1, -1 * -1, -1 * a] = ![-1, -1, 1, -a] := by
          funext i; fin_cases i <;> ring
        rw [hv] at hd2
        exact D3_1D_m1m11t.deg3_eq_zero (neg_ne_zero.mpr ha) (neg_ne_zero.mpr ha)
          (fun h ↦ ham1 (by linear_combination -h)) (fun h ↦ ha1 (by linear_combination -h)) hL2 hU2 hd2
      · by_cases hbm1 : b = -1
        · subst hbm1
          refine deg3_of_rev hLo hUp hdef fun hL1 hU1 hd1 ↦ ?_
          rw [vec4_rev'] at hd1
          refine deg3_of_scale (c := (-1 : K)) (by norm_num) hL1 hU1 hd1 fun hL2 hU2 hd2 ↦ ?_
          rw [vec4_smul'] at hd2
          have hv : ![-1 * (-1 : K), -1 * 1, -1 * -1, -1 * a] = ![1, -1, 1, -a] := by
            funext i; fin_cases i <;> ring
          rw [hv] at hd2
          exact D3_1D_1m11t.deg3_eq_zero (neg_ne_zero.mpr ha) (neg_ne_zero.mpr ha)
            (fun h ↦ ham1 (by linear_combination -h)) (fun h ↦ ha1 (by linear_combination -h)) hL2 hU2 hd2
        · by_cases hab : a = b
          · subst hab
            exact D3_1D_tm11t.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
              (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
          · by_cases hapb : a + b = 0
            · have hb_eq : b = -a := by linear_combination hapb
              subst hb_eq
              exact D3_1D_tm11mt.deg3_eq_zero ha ha (fun h ↦ ha1 (by linear_combination h))
                (fun h ↦ ham1 (by linear_combination h)) hLo hUp hdef
            · exact D3_2D_L1M1.deg3_eq_zero ha hb ha hb
                (fun h ↦ ha1 (by linear_combination h)) (fun h ↦ ham1 (by linear_combination h))
                (fun h ↦ hb1 (by linear_combination h)) (fun h ↦ hbm1 (by linear_combination h))
                (fun h ↦ hab (by linear_combination h)) hapb hLo hUp hdef

/-- **Master Open Projective 3-Torus Degree-3 Injectivity Theorem:**
For EVERY `r : Fin 4 → K` with `∀ i, r i ≠ 0` that is NOT a projective sign corner
(`¬ (∀ i, r i = r 3 ∨ r i = -r 3)`), every homogeneous degree-3 pair `(Flo, Fup)` with
`pairConsecDefect r Flo Fup = 0` satisfies `Flo = 0 ∧ Fup = 0`! -/
theorem pair_deg3_eq_zero_of_open_torus {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (hopen : ¬ (∀ i : Fin 4, r i = r 3 ∨ r i = -r 3))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 3 Flo = Flo) (hUp : homogSqPart 3 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  -- Normalize `r 2 = 1` via `pairConsecDefect_scale (r 2)⁻¹`!
  have hr2 : r 2 ≠ 0 := hr 2
  refine deg3_of_scale (inv_ne_zero hr2) hLo hUp hdef fun {Flo' Fup'} hL' hU' hd' ↦ ?_
  set p := (r 2)⁻¹ * r 0
  set q := (r 2)⁻¹ * r 1
  set t := (r 2)⁻¹ * r 3
  have hp : p ≠ 0 := mul_ne_zero (inv_ne_zero hr2) (hr 0)
  have hq : q ≠ 0 := mul_ne_zero (inv_ne_zero hr2) (hr 1)
  have ht : t ≠ 0 := mul_ne_zero (inv_ne_zero hr2) (hr 3)
  have hvec : (fun i : Fin 4 ↦ (r 2)⁻¹ * r i) = ![p, q, 1, t] := by
    funext i; fin_cases i <;> simp [p, q, t, inv_mul_cancel₀ hr2]
  rw [hvec] at hd'
  have hopen_pqt : ¬ ((p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (t = 1 ∨ t = -1)) := by
    intro ⟨hp1, hq1, ht1⟩; apply hopen; intro i
    have hmul : ∀ x : K, ((r 2)⁻¹ * x = 1 ∨ (r 2)⁻¹ * x = -1) → (x = r 2 ∨ x = -r 2) := by
      intro x hx; rcases hx with h | h
      · exact Or.inl (by have := congrArg (r 2 * ·) h; field_simp [hr2] at this; exact this)
      · exact Or.inr (by have := congrArg (r 2 * ·) h; field_simp [hr2] at this; exact this)
    have h0 := hmul (r 0) hp1; have h1 := hmul (r 1) hq1; have h3 := hmul (r 3) ht1
    fin_cases i
    · change r 0 = r 3 ∨ r 0 = -r 3
      rcases h0 with h0 | h0 <;> rcases h3 with h3 | h3
      · exact Or.inl (by rw [h0, h3])
      · exact Or.inr (by rw [h0, h3]; ring)
      · exact Or.inr (by rw [h0, h3])
      · exact Or.inl (by rw [h0, h3])
    · change r 1 = r 3 ∨ r 1 = -r 3
      rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
      · exact Or.inl (by rw [h1, h3])
      · exact Or.inr (by rw [h1, h3]; ring)
      · exact Or.inr (by rw [h1, h3])
      · exact Or.inl (by rw [h1, h3])
    · change r 2 = r 3 ∨ r 2 = -r 3
      rcases h3 with h3 | h3
      · exact Or.inl h3.symm
      · exact Or.inr (by rw [h3]; ring)
    · exact Or.inl rfl
  by_cases hp1 : p = 1
  · rw [hp1] at hd'
    exact d3_2d_1a1b hq ht (fun h ↦ hopen_pqt ⟨Or.inl hp1, h.1, h.2⟩) hL' hU' hd'
  · by_cases hpq : p = q
    · rw [hpq] at hd'
      exact d3_2d_aa1b hq ht (fun h ↦ hopen_pqt ⟨hpq.symm ▸ h.1, h.1, h.2⟩) hL' hU' hd'
    · by_cases hq1 : q = 1
      · rw [hq1] at hd'
        exact d3_2d_a11b hp ht (fun h ↦ hopen_pqt ⟨h.1, Or.inl hq1, h.2⟩) hL' hU' hd'
      · by_cases hqm1 : q = -1
        · rw [hqm1] at hd'
          exact d3_2d_am11b hp ht (fun h ↦ hopen_pqt ⟨h.1, Or.inr hqm1, h.2⟩) hL' hU' hd'
        · by_cases ht1 : t = 1
          · rw [ht1] at hd'
            refine deg3_of_rev hL' hU' hd' fun hL1 hU1 hd1 ↦ ?_
            rw [vec4_rev'] at hd1
            refine deg3_of_scale (inv_ne_zero hq) hL1 hU1 hd1 fun hL2 hU2 hd2 ↦ ?_
            rw [vec4_smul'] at hd2
            have hv : ![q⁻¹ * (1 : K), q⁻¹ * 1, q⁻¹ * q, q⁻¹ * p] = ![q⁻¹, q⁻¹, 1, q⁻¹ * p] := by
              funext i; fin_cases i <;> simp [inv_mul_cancel₀ hq]
            rw [hv] at hd2
            exact d3_2d_aa1b (inv_ne_zero hq) (mul_ne_zero (inv_ne_zero hq) hp)
              (fun ⟨h1, _⟩ ↦ by
                rcases h1 with h1 | h1
                · exact hq1 (by have := congrArg (q * ·) h1; field_simp [hq] at this; exact this.symm)
                · exact hqm1 (by have := congrArg (q * ·) h1; field_simp [hq] at this; linear_combination this))
              hL2 hU2 hd2
          · by_cases hqt : q = t
            · rw [← hqt] at hd'
              refine deg3_of_rev hL' hU' hd' fun hL1 hU1 hd1 ↦ ?_
              rw [vec4_rev'] at hd1
              refine deg3_of_scale (inv_ne_zero hq) hL1 hU1 hd1 fun hL2 hU2 hd2 ↦ ?_
              rw [vec4_smul'] at hd2
              have hv : ![q⁻¹ * q, q⁻¹ * 1, q⁻¹ * q, q⁻¹ * p] = ![1, q⁻¹, 1, q⁻¹ * p] := by
                funext i; fin_cases i <;> simp [inv_mul_cancel₀ hq]
              rw [hv] at hd2
              exact d3_2d_1a1b (inv_ne_zero hq) (mul_ne_zero (inv_ne_zero hq) hp)
                (fun ⟨h1, _⟩ ↦ by
                  rcases h1 with h1 | h1
                  · exact hq1 (by have := congrArg (q * ·) h1; field_simp [hq] at this; exact this.symm)
                  · exact hqm1 (by have := congrArg (q * ·) h1; field_simp [hq] at this; linear_combination this))
                hL2 hU2 hd2
            · have hr' : ∀ i : Fin 4, (![p, q, 1, t] : Fin 4 → K) i ≠ 0 := by
                intro i; fin_cases i <;> simp [hp, hq, ht]
              have hopen' : ¬ (∀ i : Fin 4, (![p, q, 1, t] : Fin 4 → K) i = t ∨ (![p, q, 1, t] : Fin 4 → K) i = -t) := by
                intro hall
                have h1 := hall 1; have h2 := hall 2; simp at h1 h2
                rcases h2 with h2 | h2
                · exact ht1 h2.symm
                · rcases h1 with h1 | h1
                  · exact hqm1 (by linear_combination h1 + h2)
                  · exact hq1 (by linear_combination h1 - h2)
              have hlo_e3 := D3_3D.deg3_lo_eq_e3 hp hq ht hpq hq1 hqm1 ht1 hp1 hqt hL' hU' hd'
              have hup_e3 : ∃ cUp : K, rename anti4V Fup' = C cUp * e3Segre (fun i ↦ ((![p, q, 1, t] : Fin 4 → K) i)⁻¹) := by
                have hanti := pairConsecDefect_anti hr' hd'
                have hinv_eq : (fun i : Fin 4 ↦ ((![p, q, 1, t] : Fin 4 → K) i)⁻¹) = ![p⁻¹, q⁻¹, 1, t⁻¹] := by
                  funext i; fin_cases i <;> simp
                rw [hinv_eq] at hanti ⊢
                exact D3_3D.deg3_lo_eq_e3 (inv_ne_zero hp) (inv_ne_zero hq) (inv_ne_zero ht)
                  (fun h ↦ hpq (inv_injective h))
                  (fun h ↦ hq1 (by have := congrArg (q * ·) h; field_simp [hq] at this; exact this.symm))
                  (fun h ↦ hqm1 (by have := congrArg (q * ·) h; field_simp [hq] at this; linear_combination this))
                  (fun h ↦ ht1 (by have := congrArg (t * ·) h; field_simp [ht] at this; exact this.symm))
                  (fun h ↦ hp1 (by have := congrArg (p * ·) h; field_simp [hp] at this; exact this.symm))
                  (fun h ↦ hqt (inv_injective h))
                  (homogSqPart_rename_anti4V 3 hU') (homogSqPart_rename_anti4V 3 hL') hanti
              exact deg3_kill_e3_both hr' hopen' hL' hU' hd' hlo_e3 hup_e3

/-- **Complete Open Projective 3-Torus Exclusion Theorem (`(p, q, s) ∈ (Kˣ)³ \ {±1}³`):**
Over any algebraically closed field `K` of characteristic zero, NO `ProjSegrePairData K` lies on
the open projective 3-torus! -/
theorem not_projSegrePair_of_open_torus {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ProjSegrePairData K)
    (hopen : ¬ (∀ i : Fin 4, d.r i = 1 ∨ d.r i = -1)) :
    False := by
  have hne_diag : ¬ (d.r 0 = 1 ∧ d.r 1 = 1 ∧ d.r 2 = 1) := by
    intro ⟨h0, h1, h2⟩; apply hopen; intro i; fin_cases i
    · exact Or.inl h0
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inl d.hr3
  obtain ⟨c, h2lo, h2up⟩ := exists_mobiusLevel6_homog2_zero d.hr d.hr3 hne_diag
    d.hLoMA d.hUpMA d.hLo0 d.hUp0 d.hLoGrad d.hUpGrad d.hComp
  let Plo' := mobiusLevel (levelLo c) d.Plo
  let Pup' := mobiusLevel (levelUp c) d.Pup
  have hLoMA' : ∀ v, Plo'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hUpMA' : ∀ v, Pup'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hLo0' : eval 0 Plo' = 0 := by rw [eval_zero_mobiusLevel _ d.hLoMA, d.hLo0]
  have hUp0' : eval 0 Pup' = 0 := by rw [eval_zero_mobiusLevel _ d.hUpMA, d.hUp0]
  have hLoG' : ∀ v, eval 0 (pderiv v Plo') = segreGrad d.r (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hLo0, d.hLoGrad]
  have hUpG' : ∀ v, eval 0 (pderiv v Pup') = segreGrad d.r (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ d.hUp0, d.hUpGrad]
  have hComp' : PairHasFormalCompletion Plo' Pup' :=
    pairHasFormalCompletion_mobiusLevel6 c d.hLoMA d.hUpMA d.hComp
  have hopen_r3 : ¬ (∀ i : Fin 4, d.r i = d.r 3 ∨ d.r i = -d.r 3) := by
    simpa only [d.hr3] using hopen
  -- Degree 3 vanishes!
  have h3_def := pairConsecDefect_eq_zero_of_low_zero d.r hLoMA' hUpMA' hLo0' hUp0' hLoG' hUpG' hComp'
    (by omega : 2 ≤ 3) (fun k hk2 hk3 ↦ by
      have hk : k = 2 := by omega
      rw [hk]; exact ⟨h2lo, h2up⟩)
  obtain ⟨h3lo, h3up⟩ := pair_deg3_eq_zero_of_open_torus d.hr hopen_r3
    (homogSqPart_homogSqPart 3 Plo') (homogSqPart_homogSqPart 3 Pup') h3_def
  -- Strong induction: ALL degrees `k ≥ 2` vanish!
  have hall_ge2 : ∀ k : ℕ, 2 ≤ k → homogSqPart k Plo' = 0 ∧ homogSqPart k Pup' = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk2
      by_cases hk2' : k = 2
      · rw [hk2']; exact ⟨h2lo, h2up⟩
      · by_cases hk3' : k = 3
        · rw [hk3']; exact ⟨h3lo, h3up⟩
        · have hk4 : 4 ≤ k := by omega
          have hdef_k := pairConsecDefect_eq_zero_of_low_zero d.r hLoMA' hUpMA' hLo0' hUp0' hLoG' hUpG' hComp'
            hk2 (fun m hm2 hmk ↦ ih m hmk hm2)
          exact pair_ge4_injective d.hr hk4 (homogSqPart_homogSqPart k Plo') (homogSqPart_homogSqPart k Pup') hdef_k
  -- Therefore `Plo' = linPolySegre d.r`!
  have hPlo'_eq : Plo' = linPolySegre d.r := by
    rw [← sum_homogSqPart_of_multiaffine hLoMA', Finset.sum_eq_single 1]
    · rw [homogSqPart_one_deg]; unfold linPolySegre
      refine Finset.sum_congr rfl fun v _ ↦ by rw [hLoG' v]
    · intro k _ hk1
      rcases k with _ | _ | k
      · rw [homogSqPart_zero_deg, hLo0', map_zero]
      · exact absurd rfl hk1
      · exact (hall_ge2 (k + 2) (Nat.le_add_left 2 k)).1
    · intro hnot; exact absurd (Finset.mem_range.mpr (by decide)) hnot
  exact not_e1Edge_of_mobiusLevel_linPolySegre (levelLo c) d.r
    d.hLoIrr d.hLoMA d.hLoFS d.hLoE1 hPlo'_eq

end IntegrableSystems.BHCC.GlobalO1Branch1
