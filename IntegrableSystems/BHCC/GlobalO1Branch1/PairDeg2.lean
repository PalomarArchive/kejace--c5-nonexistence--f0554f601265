module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg2Engine
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_3D
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_2D_P1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_2D_Q1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_2D_PQ
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_2D_QS
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_11t
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_1t1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_1tt
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_t11
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_t1t
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_tt1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_1D_ttt
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_0D_1m11
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_0D_1m1m1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_0D_m111
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_0D_m11m1
import IntegrableSystems.BHCC.GlobalO1Branch1.Certs.D2_0D_m1m11

/-!
# Complete Degree-2 Rigidity off the Diagonal Corner (`PairDeg2`)

Proves unconditionally over EVERY field `K` of characteristic zero and EVERY
`(p, q, s) ∈ (Kˣ)³ \ {(1, 1, 1)}` (covering the entire open projective 3-torus AND all 7 mixed
projective sign corners simultaneously!) that:
  `pair_deg2_eq_zero_of_ne_diag`:
    if `Flo, Fup` are homogeneous degree-2 multiaffine, gauge-fixed (`PairDeg2GaugeFixed`),
    and `∀ e face, pairConsecDefect ![p, q, s, 1] Flo Fup e face = 0`, then `Flo = 0 ∧ Fup = 0`!

Combined with `exists_mobiusLevel6_gaugeFixed`, EVERY consistent pair `(Plo, Pup)` with
`r = ![p, q, s, 1]` and `(p, q, s) ≠ (1, 1, 1)` admits an explicit 6-level Möbius gauge
`c : Fin 6 → K` killing BOTH `homogSqPart 2 (mobiusLevel (levelLo c) Plo) = 0` AND
`homogSqPart 2 (mobiusLevel (levelUp c) Pup) = 0`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.GlobalO1Branch1.Certs

namespace Certs

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

namespace D2_0D_1m11
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![1, -1, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun _ ↦ 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![1, -1, 1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_0D_1m11_tP, _p_Certs_D2_0D_1m11_tN, _p_Certs_D2_0D_1m11_m0, m1, m2, FPoly.eval, FMono.eval]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := fun _ h ↦ by simp [chartGuards] at h
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_0D_1m11

namespace D2_0D_1m1m1
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![1, -1, -1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun _ ↦ 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![1, -1, -1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_0D_1m1m1_tP, _p_Certs_D2_0D_1m1m1_tN, _p_Certs_D2_0D_1m1m1_m0, m1, m2, FPoly.eval, FMono.eval]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := fun _ h ↦ by simp [chartGuards] at h
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_0D_1m1m1

namespace D2_0D_m111
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![-1, 1, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun _ ↦ 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![-1, 1, 1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_0D_m111_tP, _p_Certs_D2_0D_m111_tN, _p_Certs_D2_0D_m111_m0, m1, m2, FPoly.eval, FMono.eval]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := fun _ h ↦ by simp [chartGuards] at h
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_0D_m111

namespace D2_0D_m11m1
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![-1, 1, -1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun _ ↦ 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![-1, 1, -1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_0D_m11m1_tP, _p_Certs_D2_0D_m11m1_tN, _p_Certs_D2_0D_m11m1_m0, m1, m2, FPoly.eval, FMono.eval]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := fun _ h ↦ by simp [chartGuards] at h
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_0D_m11m1

namespace D2_0D_m1m11
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![-1, -1, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun _ ↦ 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![-1, -1, 1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_0D_m1m11_tP, _p_Certs_D2_0D_m1m11_tN, _p_Certs_D2_0D_m1m11_m0, m1, m2, FPoly.eval, FMono.eval]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := fun _ h ↦ by simp [chartGuards] at h
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_0D_m1m11

namespace D2_1D_11t
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![1, 1, t, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![1, 1, t, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_11t_tP, _p_Certs_D2_1D_11t_tN, _p_Certs_D2_1D_11t_m0, _p_Certs_D2_1D_11t_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      simp [_p_Certs_D2_1D_11t_tP, _p_Certs_D2_1D_11t_tN, _p_Certs_D2_1D_11t_m0, _p_Certs_D2_1D_11t_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_11t

namespace D2_1D_1t1
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![1, t, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![1, t, 1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_1t1_tP, _p_Certs_D2_1D_1t1_tN, _p_Certs_D2_1D_1t1_m0, _p_Certs_D2_1D_1t1_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [_p_Certs_D2_1D_1t1_tP, _p_Certs_D2_1D_1t1_tN, _p_Certs_D2_1D_1t1_m0, _p_Certs_D2_1D_1t1_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
    · exact fun h0 ↦ htm1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_1t1

namespace D2_1D_1tt
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![1, t, t, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![1, t, t, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_1tt_tP, _p_Certs_D2_1D_1tt_tN, _p_Certs_D2_1D_1tt_m0, _p_Certs_D2_1D_1tt_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [_p_Certs_D2_1D_1tt_tP, _p_Certs_D2_1D_1tt_tN, _p_Certs_D2_1D_1tt_m0, _p_Certs_D2_1D_1tt_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
    · exact fun h0 ↦ htm1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_1tt

namespace D2_1D_t11
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![t, 1, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![t, 1, 1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_t11_tP, _p_Certs_D2_1D_t11_tN, _p_Certs_D2_1D_t11_m0, _p_Certs_D2_1D_t11_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [_p_Certs_D2_1D_t11_tP, _p_Certs_D2_1D_t11_tN, _p_Certs_D2_1D_t11_m0, _p_Certs_D2_1D_t11_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
    · exact fun h0 ↦ htm1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_t11

namespace D2_1D_t1t
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![t, 1, t, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![t, 1, t, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_t1t_tP, _p_Certs_D2_1D_t1t_tN, _p_Certs_D2_1D_t1t_m0, _p_Certs_D2_1D_t1t_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [_p_Certs_D2_1D_t1t_tP, _p_Certs_D2_1D_t1t_tN, _p_Certs_D2_1D_t1t_m0, _p_Certs_D2_1D_t1t_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
    · exact fun h0 ↦ htm1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_t1t

namespace D2_1D_tt1
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![t, t, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![t, t, 1, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_tt1_tP, _p_Certs_D2_1D_tt1_tN, _p_Certs_D2_1D_tt1_m0, _p_Certs_D2_1D_tt1_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [_p_Certs_D2_1D_tt1_tP, _p_Certs_D2_1D_tt1_tN, _p_Certs_D2_1D_tt1_m0, _p_Certs_D2_1D_tt1_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
    · exact fun h0 ↦ htm1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_tt1

namespace D2_1D_ttt
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![t, t, t, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => t | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![t, t, t, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_1D_ttt_tP, _p_Certs_D2_1D_ttt_tN, _p_Certs_D2_1D_ttt_m0, _p_Certs_D2_1D_ttt_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;>
      simp [_p_Certs_D2_1D_ttt_tP, _p_Certs_D2_1D_ttt_tN, _p_Certs_D2_1D_ttt_m0, _p_Certs_D2_1D_ttt_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ht
    · exact fun h0 ↦ ht1 (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_1D_ttt

namespace D2_2D_P1
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![1, a, b, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => a | 1 => b | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![1, a, b, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_2D_P1_tP, _p_Certs_D2_2D_P1_tN, _p_Certs_D2_2D_P1_m0, _p_Certs_D2_2D_P1_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [_p_Certs_D2_2D_P1_tP, _p_Certs_D2_2D_P1_tN, _p_Certs_D2_2D_P1_m0, _p_Certs_D2_2D_P1_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ha
    · exact hb
    · exact fun h0 ↦ ha1 (by linear_combination h0)
    · exact fun h0 ↦ hb1 (by linear_combination h0)
    · exact fun h0 ↦ hab (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_2D_P1

namespace D2_2D_PQ
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![a, a, b, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => a | 1 => b | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![a, a, b, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_2D_PQ_tP, _p_Certs_D2_2D_PQ_tN, _p_Certs_D2_2D_PQ_m0, _p_Certs_D2_2D_PQ_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [_p_Certs_D2_2D_PQ_tP, _p_Certs_D2_2D_PQ_tN, _p_Certs_D2_2D_PQ_m0, _p_Certs_D2_2D_PQ_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ha
    · exact hb
    · exact fun h0 ↦ ha1 (by linear_combination h0)
    · exact fun h0 ↦ hb1 (by linear_combination h0)
    · exact fun h0 ↦ hab (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_2D_PQ

namespace D2_2D_Q1
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![a, 1, b, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => a | 1 => b | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![a, 1, b, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_2D_Q1_tP, _p_Certs_D2_2D_Q1_tN, _p_Certs_D2_2D_Q1_m0, _p_Certs_D2_2D_Q1_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [_p_Certs_D2_2D_Q1_tP, _p_Certs_D2_2D_Q1_tN, _p_Certs_D2_2D_Q1_m0, _p_Certs_D2_2D_Q1_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ha
    · exact hb
    · exact fun h0 ↦ ha1 (by linear_combination h0)
    · exact fun h0 ↦ hb1 (by linear_combination h0)
    · exact fun h0 ↦ hab (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_2D_Q1

namespace D2_2D_QS
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (ha1 : a ≠ 1) (hb1 : b ≠ 1) (hab : a ≠ b)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![a, b, b, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => a | 1 => b | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![a, b, b, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_2D_QS_tP, _p_Certs_D2_2D_QS_tN, _p_Certs_D2_2D_QS_m0, _p_Certs_D2_2D_QS_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;>
      simp [_p_Certs_D2_2D_QS_tP, _p_Certs_D2_2D_QS_tN, _p_Certs_D2_2D_QS_m0, _p_Certs_D2_2D_QS_m1, m2, FPoly.eval, FMono.eval, c]
    · exact ha
    · exact hb
    · exact fun h0 ↦ ha1 (by linear_combination h0)
    · exact fun h0 ↦ hb1 (by linear_combination h0)
    · exact fun h0 ↦ hab (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_2D_QS

namespace D2_3D
private theorem deg2_eq_zero {K : Type*} [Field K] [CharZero K]
    {p q s : K} (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (hp1 : p ≠ 1) (hq1 : q ≠ 1) (hpq : p ≠ q) (hqs : q ≠ s)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![p, q, s, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  let c : ℕ → K := fun n ↦ match n with | 0 => p | 1 => q | 2 => s | _ => 0
  have hrSub : ∀ i : Fin 4, FPoly.eval (chartRSub i) c = (![p, q, s, 1] : Fin 4 → K) i := by
    intro i; fin_cases i <;> simp [chartRSub, vec4, _p_Certs_D2_3D_tP, _p_Certs_D2_3D_tN, _p_Certs_D2_3D_m0, _p_Certs_D2_3D_m1, m2, FPoly.eval, FMono.eval, c]
  have hguards : ∀ g ∈ chartGuards, FPoly.eval g c ≠ 0 := by
    intro g hg; unfold chartGuards at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [_p_Certs_D2_3D_tP, _p_Certs_D2_3D_tN, _p_Certs_D2_3D_m0, _p_Certs_D2_3D_m1, m2, FPoly.eval, FMono.eval, c]
    · exact hp
    · exact hq
    · exact hs
    · exact fun h0 ↦ hp1 (by linear_combination h0)
    · exact fun h0 ↦ hq1 (by linear_combination h0)
    · exact fun h0 ↦ hpq (by linear_combination h0)
    · exact fun h0 ↦ hqs (by linear_combination h0)
  exact pair_deg2_eq_zero_of_certValid hrSub hLo hUp hgf hdef hguards cert_valid

end D2_3D

end Certs

private theorem d2_1t1 {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ e face, pairConsecDefect ![1, t, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases htm1 : t = -1
  · subst htm1; exact D2_0D_1m11.deg2_eq_zero hLo hUp hgf hdef
  · exact D2_1D_1t1.deg2_eq_zero ht ht1 htm1 hLo hUp hgf hdef

private theorem d2_1tt {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ e face, pairConsecDefect ![1, t, t, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases htm1 : t = -1
  · subst htm1; exact D2_0D_1m1m1.deg2_eq_zero hLo hUp hgf hdef
  · exact D2_1D_1tt.deg2_eq_zero ht ht1 htm1 hLo hUp hgf hdef

private theorem d2_t11 {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ e face, pairConsecDefect ![t, 1, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases htm1 : t = -1
  · subst htm1; exact D2_0D_m111.deg2_eq_zero hLo hUp hgf hdef
  · exact D2_1D_t11.deg2_eq_zero ht ht1 htm1 hLo hUp hgf hdef

private theorem d2_tt1 {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ e face, pairConsecDefect ![t, t, 1, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases htm1 : t = -1
  · subst htm1; exact D2_0D_m1m11.deg2_eq_zero hLo hUp hgf hdef
  · exact D2_1D_tt1.deg2_eq_zero ht ht1 htm1 hLo hUp hgf hdef

private theorem d2_t1t {K : Type*} [Field K] [CharZero K] {t : K} (ht : t ≠ 0) (ht1 : t ≠ 1)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ e face, pairConsecDefect ![t, 1, t, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases htm1 : t = -1
  · subst htm1; exact D2_0D_m11m1.deg2_eq_zero hLo hUp hgf hdef
  · exact D2_1D_t1t.deg2_eq_zero ht ht1 htm1 hLo hUp hgf hdef

/-- **Master Degree-2 Rigidity Theorem on `(Kˣ)³ \ {(1, 1, 1)}`:** -/
theorem pair_deg2_eq_zero_of_ne_diag {K : Type*} [Field K] [CharZero K]
    {p q s : K} (hp : p ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0)
    (hne : ¬ (p = 1 ∧ q = 1 ∧ s = 1))
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hLo : homogSqPart 2 Flo = Flo) (hUp : homogSqPart 2 Fup = Fup)
    (hgf : PairDeg2GaugeFixed Flo Fup)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect ![p, q, s, 1] Flo Fup e face = 0) :
    Flo = 0 ∧ Fup = 0 := by
  by_cases hp1 : p = 1
  · subst hp1
    by_cases hq1 : q = 1
    · subst hq1
      have hs1 : s ≠ 1 := fun h ↦ hne ⟨rfl, rfl, h⟩
      exact D2_1D_11t.deg2_eq_zero hs hs1 hLo hUp hgf hdef
    · by_cases hs1 : s = 1
      · subst hs1; exact d2_1t1 hq hq1 hLo hUp hgf hdef
      · by_cases hqs : q = s
        · subst hqs; exact d2_1tt hq hq1 hLo hUp hgf hdef
        · exact D2_2D_P1.deg2_eq_zero hq hs hq1 hs1 hqs hLo hUp hgf hdef
  · by_cases hq1 : q = 1
    · subst hq1
      by_cases hs1 : s = 1
      · subst hs1; exact d2_t11 hp hp1 hLo hUp hgf hdef
      · by_cases hps : p = s
        · subst hps; exact d2_t1t hp hp1 hLo hUp hgf hdef
        · exact D2_2D_Q1.deg2_eq_zero hp hs hp1 hs1 hps hLo hUp hgf hdef
    · by_cases hpq : p = q
      · subst hpq
        by_cases hs1 : s = 1
        · subst hs1; exact d2_tt1 hp hp1 hLo hUp hgf hdef
        · by_cases hps : p = s
          · subst hps; exact D2_1D_ttt.deg2_eq_zero hp hp1 hLo hUp hgf hdef
          · exact D2_2D_PQ.deg2_eq_zero hp hs hp1 hs1 hps hLo hUp hgf hdef
      · by_cases hqs : q = s
        · subst hqs
          exact D2_2D_QS.deg2_eq_zero hp hq hp1 hq1 hpq hLo hUp hgf hdef
        · exact D2_3D.deg2_eq_zero hp hq hs hp1 hq1 hpq hqs hLo hUp hgf hdef

/-- **Direct 6-Level Möbius Degree-2 Annihilation Theorem on `(Kˣ)³ \ {(1, 1, 1)}`:** -/
theorem exists_mobiusLevel6_homog2_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0) (hr3 : r 3 = 1)
    (hne : ¬ (r 0 = 1 ∧ r 1 = 1 ∧ r 2 = 1))
    {Plo Pup : MvPolynomial (Vertex 4) K}
    (hLoMA : ∀ v, Plo.degreeOf v ≤ 1) (hUpMA : ∀ v, Pup.degreeOf v ≤ 1)
    (hLo0 : eval 0 Plo = 0) (hUp0 : eval 0 Pup = 0)
    (hLoG : ∀ v, eval 0 (pderiv v Plo) = segreGrad r (vtxBit v))
    (hUpG : ∀ v, eval 0 (pderiv v Pup) = segreGrad r (vtxBit v))
    (hc : PairHasFormalCompletion Plo Pup) :
    ∃ c : Fin 6 → K,
      homogSqPart 2 (mobiusLevel (levelLo c) Plo) = 0 ∧
      homogSqPart 2 (mobiusLevel (levelUp c) Pup) = 0 := by
  obtain ⟨c, hgf⟩ := exists_mobiusLevel6_gaugeFixed hr hLo0 hUp0 hLoG hUpG
  refine ⟨c, ?_⟩
  let Plo' := mobiusLevel (levelLo c) Plo
  let Pup' := mobiusLevel (levelUp c) Pup
  have hLoMA' : ∀ v, Plo'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hUpMA' : ∀ v, Pup'.degreeOf v ≤ 1 := degreeOf_mobiusLevel_le_one _ _
  have hLo0' : eval 0 Plo' = 0 := by rw [eval_zero_mobiusLevel _ hLoMA, hLo0]
  have hUp0' : eval 0 Pup' = 0 := by rw [eval_zero_mobiusLevel _ hUpMA, hUp0]
  have hLoG' : ∀ v, eval 0 (pderiv v Plo') = segreGrad r (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ hLo0, hLoG]
  have hUpG' : ∀ v, eval 0 (pderiv v Pup') = segreGrad r (vtxBit v) := fun v ↦ by
    rw [eval_zero_pderiv_mobiusLevel _ hUp0, hUpG]
  have hc' : PairHasFormalCompletion Plo' Pup' :=
    pairHasFormalCompletion_mobiusLevel6 c hLoMA hUpMA hc
  have hdef : ∀ (e : Fin 26 → K) (face : Fin 4),
      pairConsecDefect r (homogSqPart 2 Plo') (homogSqPart 2 Pup') e face = 0 :=
    pairConsecDefect_eq_zero_of_low_zero r hLoMA' hUpMA' hLo0' hUp0' hLoG' hUpG' hc' le_rfl
      (fun k h2 hk ↦ by omega)
  have hr_eq : r = ![r 0, r 1, r 2, 1] := by funext i; fin_cases i <;> simp [hr3]
  rw [hr_eq] at hdef
  exact pair_deg2_eq_zero_of_ne_diag (hr 0) (hr 1) (hr 2) hne
    (homogSqPart_homogSqPart 2 Plo') (homogSqPart_homogSqPart 2 Pup') hgf hdef

end IntegrableSystems.BHCC.GlobalO1Branch1
