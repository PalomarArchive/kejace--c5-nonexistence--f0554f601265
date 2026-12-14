module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDagEngine
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_3D
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_2D_L0
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_2D_L1
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_2D_R0
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_111t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_tt11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_tt1t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_m111t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_1m11t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_1t11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_1D_1t1t
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_0D_1m111
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_0D_m1m111
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_0D_m11m11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_0D_m1m1m11
public import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D4_0D_1111

/-!
# Complete All-Torus Degree-4 Pair Injectivity (`pair_deg4_injective`, ALL `r ∈ (Kˣ)⁴`)

Proves unconditionally over EVERY field `K` of characteristic zero and EVERY `r : Fin 4 → K` with
`∀ i, r i ≠ 0` (including the open 4-torus, ALL 7 mixed projective sign corners, AND the diagonal
corner `(1, 1, 1, 1)`!) that for homogeneous degree-4 multiaffine `(Flo, Fup)`:
  `∀ e face, pairConsecDefect r Flo Fup e face = 0 → Flo = 0 ∧ Fup = 0`.

Covering architecture (16 tiny pure-kernel `NodeBank` certificates, `max_terms ≤ 4` everywhere):
- Normalize `r 2 = 1` via `pairConsecDefect_scale (r 2)⁻¹`.
- **3D generic (`D4_3D`)**: `r = (l0*l1, l1, 1, l3)` off `l0=1, l1=1, l0*l1=1, l1=l3` (`l1=l3`
  reduces to `r0'=1` via `pairConsecDefect_rev` + `pairConsecDefect_scale r1⁻¹`).
- **3 × 2D**: `(a, a, 1, b)`, `(a, 1, 1, b)`, `(1, a, 1, b)`.
- **7 × 1D**: `(1,1,1,t)`, `(t,t,1,1)`, `(t,t,1,t)`, `(-1,1,1,t)`, `(1,-1,1,t)`, `(1,t,1,1)`, `(1,t,1,t)`.
- **5 × 0D (pure `ℤ`)**: `(1,-1,1,1)`, `(-1,-1,1,1)`, `(-1,1,-1,1)`, `(-1,-1,-1,1)`, `(1,1,1,1)`.
- Antipodal duality `pairConsecDefect_anti` immediately kills `Fup = 0` as well!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.GlobalO1Branch1.Certs

private theorem deg4_lo_of_rev {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (hrev : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 4 Flo' = Flo' → homogSqPart 4 Fup' = Fup' →
      (∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (r ∘ Fin.rev) Flo' Fup' e face = 0) →
      Flo' = 0) : Flo = 0 := by
  have h0 := hrev (homogSqPart_rename_revV4 4 hLo) (homogSqPart_rename_revV4 4 hUp)
    (pairConsecDefect_rev hdef)
  have hback := congrArg (rename revV4) h0
  rw [map_zero, rename_rename] at hback
  have hid : revV4 ∘ revV4 = id := by funext v; exact revV4_revV4 v
  rwa [hid, rename_id] at hback

private theorem deg4_lo_of_scale {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {c : K} (hc : c ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (hsc : ∀ {Flo' Fup' : MvPolynomial (Vertex 4) K},
      homogSqPart 4 Flo' = Flo' → homogSqPart 4 Fup' = Fup' →
      (∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect (fun i ↦ c * r i) Flo' Fup' e face = 0) →
      Flo' = 0) : Flo = 0 := by
  obtain ⟨hLo', hUp', hdef', hback, _⟩ := pairConsecDefect_scale hc (by omega : 1 ≤ 4) hLo hUp hdef
  exact hback (hsc hLo' hUp' hdef')

private theorem vec4_eq {K : Type*} {a b c d : K} {r : Fin 4 → K}
    (h0 : r 0 = a) (h1 : r 1 = b) (h2 : r 2 = c) (h3 : r 3 = d) : r = ![a, b, c, d] := by
  funext i; fin_cases i <;> assumption

private theorem vec4_rev {K : Type*} (a b c d : K) :
    (![a, b, c, d] : Fin 4 → K) ∘ Fin.rev = ![d, c, b, a] := by
  funext i; fin_cases i <;> rfl

private theorem vec4_smul {K : Type*} [Mul K] (s a b c d : K) :
    (fun i : Fin 4 ↦ s * (![a, b, c, d] : Fin 4 → K) i) = ![s * a, s * b, s * c, s * d] := by
  funext i; fin_cases i <;> rfl

/-- Helper: `r = (1, 1, 1, t)` for any `t ≠ 0`. -/
private theorem deg4_lo_111t {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![1, 1, 1, t] Flo Fup e face = 0) : Flo = 0 := by
  by_cases ht1 : t = 1
  · subst ht1; exact D4_0D_1111.lo_eq_zero hLo hUp hdef
  · by_cases htm1 : t = -1
    · subst htm1
      refine deg4_lo_of_scale (c := (-1 : K)) (by norm_num) hLo hUp hdef fun hL' hU' hd' ↦ ?_
      rw [vec4_smul] at hd'
      have hvec : ![-1 * (1 : K), -1 * 1, -1 * 1, -1 * -1] = ![-1, -1, -1, 1] := by
        funext i; fin_cases i <;> norm_num
      rw [hvec] at hd'
      exact D4_0D_m1m1m11.lo_eq_zero hL' hU' hd'
    · exact D4_1D_111t.lo_eq_zero ht ht1 htm1 hLo hUp hdef

/-- Helper: `r = (-1, 1, 1, t)` for any `t ≠ 0`. -/
private theorem deg4_lo_m111t {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![-1, 1, 1, t] Flo Fup e face = 0) : Flo = 0 := by
  by_cases ht1 : t = 1
  · subst ht1
    refine deg4_lo_of_rev hLo hUp hdef fun hL' hU' hd' ↦ ?_
    rw [vec4_rev] at hd'
    exact deg4_lo_111t (by norm_num : (-1 : K) ≠ 0) hL' hU' hd'
  · exact D4_1D_m111t.lo_eq_zero ht ht1 hLo hUp hdef

/-- Helper: `r = (1, -1, 1, t)` for any `t ≠ 0`. -/
private theorem deg4_lo_1m11t {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![1, -1, 1, t] Flo Fup e face = 0) : Flo = 0 := by
  by_cases ht1 : t = 1
  · subst ht1; exact D4_0D_1m111.lo_eq_zero hLo hUp hdef
  · by_cases htm1 : t = -1
    · subst htm1
      refine deg4_lo_of_rev hLo hUp hdef fun hL' hU' hd' ↦ ?_
      rw [vec4_rev] at hd'
      exact D4_0D_m11m11.lo_eq_zero hL' hU' hd'
    · exact D4_1D_1m11t.lo_eq_zero ht ht1 htm1 hLo hUp hdef

/-- Helper: `r = (1, a, 1, b)` for any `a, b ≠ 0`. -/
private theorem deg4_lo_1a1b {K : Type*} [Field K] [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![1, a, 1, b] Flo Fup e face = 0) : Flo = 0 := by
  by_cases ha1 : a = 1
  · subst ha1; exact deg4_lo_111t hb hLo hUp hdef
  · by_cases ham1 : a = -1
    · subst ham1; exact deg4_lo_1m11t hb hLo hUp hdef
    · by_cases hb1 : b = 1
      · subst hb1; exact D4_1D_1t11.lo_eq_zero ha ha1 ham1 hLo hUp hdef
      · by_cases hab : a = b
        · subst hab; exact D4_1D_1t1t.lo_eq_zero ha ha1 ham1 hLo hUp hdef
        · exact D4_2D_R0.lo_eq_zero ha hb ha1 ham1 hb1 hab hLo hUp hdef

/-- Helper: `r = (a, a, 1, b)` for any `a, b ≠ 0`. -/
private theorem deg4_lo_aa1b {K : Type*} [Field K] [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![a, a, 1, b] Flo Fup e face = 0) : Flo = 0 := by
  by_cases ha1 : a = 1
  · subst ha1; exact deg4_lo_111t hb hLo hUp hdef
  · by_cases hb1 : b = 1
    · subst hb1
      by_cases ham1 : a = -1
      · subst ham1; exact D4_0D_m1m111.lo_eq_zero hLo hUp hdef
      · exact D4_1D_tt11.lo_eq_zero ha ha1 ham1 hLo hUp hdef
    · by_cases hab : a = b
      · subst hab; exact D4_1D_tt1t.lo_eq_zero ha ha1 hLo hUp hdef
      · exact D4_2D_L0.lo_eq_zero ha hb ha1 hb1 hab hLo hUp hdef

/-- Helper: `r = (a, 1, 1, b)` for any `a, b ≠ 0`. -/
private theorem deg4_lo_a11b {K : Type*} [Field K] [CharZero K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ e face, pairConsecDefect ![a, 1, 1, b] Flo Fup e face = 0) : Flo = 0 := by
  by_cases ha1 : a = 1
  · subst ha1; exact deg4_lo_111t hb hLo hUp hdef
  · by_cases ham1 : a = -1
    · subst ham1; exact deg4_lo_m111t hb hLo hUp hdef
    · by_cases hb1 : b = 1
      · subst hb1
        refine deg4_lo_of_rev hLo hUp hdef fun hL' hU' hd' ↦ ?_
        rw [vec4_rev] at hd'; exact deg4_lo_111t ha hL' hU' hd'
      · by_cases hbm1 : b = -1
        · subst hbm1
          refine deg4_lo_of_rev hLo hUp hdef fun hL' hU' hd' ↦ ?_
          rw [vec4_rev] at hd'; exact deg4_lo_m111t ha hL' hU' hd'
        · exact D4_2D_L1.lo_eq_zero ha hb ha1 ham1 hb1 hbm1 hLo hUp hdef

/-- **All-Torus Degree-4 `Flo = 0` Theorem (ALL `r ∈ (Kˣ)⁴`):** -/
theorem pair_deg4_lo_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 := by
  refine deg4_lo_of_scale (c := (r 2)⁻¹) (inv_ne_zero (hr 2)) hLo hUp hdef fun hL' hU' hd' ↦ ?_
  set r0 := (r 2)⁻¹ * r 0
  set r1 := (r 2)⁻¹ * r 1
  set r3 := (r 2)⁻¹ * r 3
  have hr0 : r0 ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 0)
  have hr1 : r1 ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
  have hr3 : r3 ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
  have hr_eq : (fun i : Fin 4 ↦ (r 2)⁻¹ * r i) = ![r0, r1, 1, r3] := by
    refine vec4_eq rfl rfl (inv_mul_cancel₀ (hr 2)) rfl
  rw [hr_eq] at hd'
  by_cases h01 : r0 = r1
  · rw [h01] at hd'; exact deg4_lo_aa1b hr1 hr3 hL' hU' hd'
  · by_cases h1 : r1 = 1
    · rw [h1] at hd'; exact deg4_lo_a11b hr0 hr3 hL' hU' hd'
    · by_cases h0 : r0 = 1
      · rw [h0] at hd'; exact deg4_lo_1a1b hr1 hr3 hL' hU' hd'
      · by_cases h13 : r1 = r3
        · rw [← h13] at hd'
          refine deg4_lo_of_rev hL' hU' hd' fun hL2 hU2 hd2 ↦ ?_
          rw [vec4_rev] at hd2
          refine deg4_lo_of_scale (c := r1⁻¹) (inv_ne_zero hr1) hL2 hU2 hd2 fun hL3 hU3 hd3 ↦ ?_
          rw [vec4_smul] at hd3
          have hvec : ![r1⁻¹ * r1, r1⁻¹ * 1, r1⁻¹ * r1, r1⁻¹ * r0] = ![1, r1⁻¹, 1, r1⁻¹ * r0] := by
            funext i; fin_cases i <;> simp [inv_mul_cancel₀ hr1]
          rw [hvec] at hd3
          exact deg4_lo_1a1b (inv_ne_zero hr1) (mul_ne_zero (inv_ne_zero hr1) hr0) hL3 hU3 hd3
        · set l0 := r0 * r1⁻¹
          have hl0 : l0 ≠ 0 := mul_ne_zero hr0 (inv_ne_zero hr1)
          have hl01 : l0 * r1 = r0 := inv_mul_cancel_right₀ hr1 r0
          have hl0_1 : l0 ≠ 1 := fun h ↦ h01 (by rw [← hl01, h, one_mul])
          have hvec : ![r0, r1, 1, r3] = ![l0 * r1, r1, 1, r3] := by rw [hl01]
          rw [hvec] at hd'
          exact D4_3D.lo_eq_zero hl0 hr1 hr3 hl0_1 h1 (hl01.symm ▸ h0) h13 hL' hU' hd'

/-- **Master All-Torus Degree-4 Pair Injectivity Theorem (`ALL r ∈ (Kˣ)⁴`):**
Over EVERY field `K` of characteristic zero and EVERY `r : Fin 4 → K` with `∀ i, r i ≠ 0`
(open 4-torus, ALL 7 mixed sign corners, AND `(1, 1, 1, 1)`!), if `Flo, Fup` are homogeneous
squarefree of degree 4 and `∀ e face, pairConsecDefect r Flo Fup e face = 0`,
then `Flo = 0 ∧ Fup = 0`! -/
theorem pair_deg4_injective {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 4 Flo = Flo) (hUp : homogSqPart 4 Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  constructor
  · exact pair_deg4_lo_eq_zero hr hLo hUp hdef
  · have hLo' : homogSqPart 4 (rename anti4V Fup) = rename anti4V Fup := homogSqPart_rename_anti4V 4 hUp
    have hUp' : homogSqPart 4 (rename anti4V Flo) = rename anti4V Flo := homogSqPart_rename_anti4V 4 hLo
    have hanti := pair_deg4_lo_eq_zero (fun i ↦ inv_ne_zero (hr i)) hLo' hUp'
      (pairConsecDefect_anti hr hdef)
    have hback := congrArg (rename anti4V) hanti
    rw [map_zero, rename_rename] at hback
    have hid : anti4V ∘ anti4V = id := by funext v i; simp [anti4V]
    rwa [hid, rename_id] at hback

/-- **Unified All-Torus Higher-Degree Pair Injectivity (`d ≥ 4`, ALL `r ∈ (Kˣ)⁴`):** -/
theorem pair_ge4_injective {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {d : ℕ} (hd : 4 ≤ d)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart d Flo = Flo) (hUp : homogSqPart d Fup = Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  rcases Nat.eq_or_lt_of_le hd with rfl | hgt
  · exact pair_deg4_injective hr hLo hUp hdef
  · exact pair_high_deg_injective hr (by omega) hLo hUp hdef

end IntegrableSystems.BHCC.GlobalO1Branch1
