/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ4
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ5
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ5c
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ6
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ7
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03TreeZ8

/-!
# Sing cell `{0,3}`: the gradient lies in the exceptional locus (`World2S2ZSing03Main`)

The exceptional dichotomy of `docs/conjectures/o1-sing03-close.md` (sections 4 and 5), kernel-checked.

* `s03_good_of_locus`: every point of `CertTwo03Locus` with `g 1 = g 2 = 0`, `g 0 g 3 ≠ 0` and
  `c 0 + c 1 + c 2 + c 3 = 0` lies in `E1 ∪ … ∪ E7`, or has a set of onto faces with a full closure.
  The case split follows the disjuncts of `CertTwo03Locus` (eight polynomial charts); on each chart
  the generated case tree (`World2S2ZSing03Tree*`) ends in dual closure certificates or in leaves of
  the exceptional sets. This proves in Lean that `E1 … E7` exhaust the exceptional locus.
* `singData_two03_exc`: for `SingData Q` with `W₃` support `{0,3}`, the normalized gradient at every
  nondegenerate `x` lies in `E1 ∪ … ∪ E7` (a full closure contradicts `SingData.hS2Z`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- **The exceptional dichotomy on `CertTwo03Locus`.** -/
theorem s03_good_of_locus [CharZero K] {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hloc : CertTwo03Locus c a g) (hg0 : g 0 ≠ 0) (hg3 : g 3 ≠ 0)
    (hc : c 0 + c 1 + c 2 + c 3 = 0) :
    S03GoodP (c 0) (c 1) (c 2) (c 3) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (g 0) (g 3) := by
  rcases hloc with ⟨hc0, hc3, ha0, ha1, ha3, ha4, ha5⟩ | ⟨hc1, hc2, ha0, ha2, ha5, ha14⟩ |
    ⟨hg, ha05, u, v, huv, e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hg, h4⟩
  · -- B1: the whole branch is `E1`
    exact Or.inl (Or.inl ⟨hc0, hc3, by linear_combination hc - hc0 - hc3, ha0, ha1, ha3, ha4, ha5⟩)
  · -- B2: chart Z2
    exact S03GoodP_congr rfl hc1 hc2 (by linear_combination hc - hc1 - hc2) ha0 rfl ha2 rfl
      ha14.symm ha5 rfl rfl (s03_node_Z2_0 (c 0) (a 1) (a 3) (g 0) (g 3) hg0 hg3)
  · -- B3
    by_cases hv : v = 0
    · -- `v = 0`: chart Z6
      have hu : u ≠ 0 := huv.resolve_right (not_not.mpr hv)
      have hc1 : c 1 = 0 := by
        have : u * c 1 = 0 := by rw [e1, hv, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hu
      have hc2 : c 2 = 0 := by
        have : c 1 - c 2 = 0 := (mul_eq_zero.mp e2).resolve_left hu
        linear_combination hc1 - this
      have ha2 : a 2 = 0 := by
        have : u * a 2 = 0 := by rw [e5, hv, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hu
      have ha145 : a 1 + a 4 - a 5 = 0 := by
        have : u * (a 1 + a 4 - a 5) = 0 := by rw [e7, hv, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hu
      exact S03GoodP_congr rfl hc1 hc2 (by linear_combination hc - hc1 - hc2) ha05
        (by linear_combination ha145) ha2 rfl rfl rfl rfl hg.symm
        (s03_node_Z6_0 (c 0) (a 3) (a 4) (a 5) (g 0) hg0)
    · -- `v ≠ 0`: normalize `w = u / v`
      obtain ⟨w, rfl⟩ : ∃ w, u = w * v := ⟨u / v, by field_simp⟩
      have f1 : c 0 = w * c 1 := by
        have : v * (c 0 - w * c 1) = 0 := by linear_combination -e1
        linear_combination (mul_eq_zero.mp this).resolve_left hv
      have f2 : w * (c 1 - c 2) = 0 := by
        have : v * (w * (c 1 - c 2)) = 0 := by linear_combination e2
        exact (mul_eq_zero.mp this).resolve_left hv
      have f3 : c 3 = w * c 2 := by
        have : v * (c 3 - w * c 2) = 0 := by linear_combination -e3
        linear_combination (mul_eq_zero.mp this).resolve_left hv
      have f4 : c 0 - c 3 = 0 := (mul_eq_zero.mp e4).resolve_left hv
      have f5 : a 5 = w * a 2 := by
        have : v * (a 5 - w * a 2) = 0 := by linear_combination -e5
        linear_combination (mul_eq_zero.mp this).resolve_left hv
      have f6 : a 1 - a 4 = 0 := (mul_eq_zero.mp e6).resolve_left hv
      have f7 : w * (a 1 + a 4 - a 5) = a 1 + a 3 - a 5 := by
        have : v * (w * (a 1 + a 4 - a 5) - (a 1 + a 3 - a 5)) = 0 := by linear_combination e7
        linear_combination (mul_eq_zero.mp this).resolve_left hv
      by_cases hw : w = 0
      · -- chart Z3
        subst hw
        exact S03GoodP_congr (by linear_combination f1) rfl
          (by linear_combination hc - f1 - f3) (by linear_combination f3)
          (by linear_combination ha05 + f5) (by linear_combination f6) rfl
          (by linear_combination -f7 + f5 - f6) rfl (by linear_combination f5) rfl hg.symm
          (s03_node_Z3_0 (c 1) (a 2) (a 4) (g 0) hg0)
      · have hc12 : c 1 - c 2 = 0 := (mul_eq_zero.mp f2).resolve_left hw
        by_cases hc1 : c 1 = 0
        · -- `c = 0`
          have hc2 : c 2 = 0 := by linear_combination hc1 - hc12
          have hc0 : c 0 = 0 := by rw [f1, hc1, mul_zero]
          have hc3 : c 3 = 0 := by rw [f3, hc2, mul_zero]
          by_cases ha2 : a 2 = 0
          · -- chart Z2 with `c0 = 0`
            have ha5 : a 5 = 0 := by rw [f5, ha2, mul_zero]
            exact S03GoodP_congr hc0 hc1 hc2 (by linear_combination hc3) (by linear_combination ha05 + ha5)
              rfl ha2 rfl (by linear_combination -f6) ha5 rfl rfl
              (s03_node_Z2_0 0 (a 1) (a 3) (g 0) (g 3) hg0 hg3)
          · -- charts Z5 (`a 3 ≠ 0`) and Z5c (`a 3 = 0`)
            by_cases ha3 : a 3 = 0
            · have h12 : (1 : K) - 2 * w ≠ 0 := by
                intro h0
                have hw2 : w = 1 / 2 := by linear_combination (-1 / 2 : K) * h0
                subst hw2
                exact ha2 (by linear_combination 4 * f7 + 2 * f6 + 4 * ha3 - 2 * f5)
              obtain ⟨s, hs⟩ : ∃ s, a 2 = s * (1 - 2 * w) := ⟨a 2 / (1 - 2 * w), by field_simp⟩
              have ha1 : a 1 = s * w - s * w ^ 2 := by
                have : (1 - 2 * w) * (a 1 - (s * w - s * w ^ 2)) = 0 := by
                  linear_combination -f7 - w * f6 - ha3 + (1 - w) * f5 + (1 - w) * w * hs
                linear_combination (mul_eq_zero.mp this).resolve_left h12
              exact S03GoodP_congr hc0 hc1 hc2 hc3 (by linear_combination ha05 + f5 + w * hs)
                (by linear_combination ha1) (by linear_combination hs) ha3
                (by linear_combination ha1 - f6) (by linear_combination f5 + w * hs) rfl hg.symm
                (s03_node_Z5c_0 s w (g 0) hg0)
            · obtain ⟨b, hb⟩ : ∃ b, a 4 = b * a 2 := ⟨a 4 / a 2, by field_simp⟩
              have hn : b + w ^ 2 + (-1) * w + (-2) * b * w ≠ 0 := by
                intro h0
                apply ha3
                linear_combination -f7 + (w - 1) * f6 + (2 * w - 1) * hb + (1 - w) * f5 - a 2 * h0
              exact S03GoodP_congr hc0 hc1 hc2 hc3 (by linear_combination ha05 + f5)
                (by linear_combination f6 + hb) rfl
                (by linear_combination -f7 + (w - 1) * f6 + (2 * w - 1) * hb + (1 - w) * f5)
                (by linear_combination hb) (by linear_combination f5) rfl hg.symm
                (s03_node_Z5_0 (a 2) b w (g 0) hn hg0 ha2)
        · -- `w = -1`: chart Z4
          have hw1 : w = -1 := by
            have : (2 : K) * (c 1 * (1 + w)) = 0 := by linear_combination hc - f1 - f3 + (1 + w) * hc12
            have h2 := (mul_eq_zero.mp this).resolve_left two_ne_zero
            linear_combination (mul_eq_zero.mp h2).resolve_left hc1
          subst hw1
          exact S03GoodP_congr (by linear_combination f4) (by linear_combination f3 + hc12)
            (by linear_combination f3) rfl ha05 (by linear_combination f6)
            (by linear_combination f5) (by linear_combination -f7 - 2 * f6) rfl rfl rfl hg.symm
            (s03_node_Z4_0 (c 3) (a 4) (a 5) (g 0) hg0)
  · -- B4
    rcases h4 with ⟨hc1, hc2, ha2, ha05, ha145⟩ | ⟨ha05, hc03, ha145, t, e1, e2, e3, e4, e5⟩
    · -- chart Z7
      exact S03GoodP_congr rfl hc1 hc2 (by linear_combination hc - hc1 - hc2)
        (by linear_combination ha05) (by linear_combination ha145) ha2 rfl rfl rfl rfl
        (by linear_combination hg)
        (s03_node_Z7_0 (c 0) (a 3) (a 4) (a 5) (g 0) hg0)
    · -- chart Z8
      have hc12 : c 1 + c 2 = 0 := by linear_combination hc - hc03
      exact S03GoodP_congr (by linear_combination e1 + t * hc12) (by linear_combination hc12) rfl
        (by linear_combination e2) (by linear_combination ha05 + e4)
        (by linear_combination ha145 - 2 * e4) rfl (by linear_combination e5 - t * e4) rfl
        (by linear_combination e4) rfl (by linear_combination hg)
        (s03_node_Z8_0 t (c 2) (a 2) (a 4) (g 0) hg0)

/-- **The gradient of the Sing cell `{0,3}` lies in the exceptional locus.** For `SingData Q` with
`W₃` support `{0,3}`, at every nondegenerate `x` the normalized gradient lies in `E1 ∪ … ∪ E7`. -/
theorem singData_two03_exc [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 3})
    (x : Fin 4 → K) (hx : NondegOnW3 Q {0, 3} x) :
    S03ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0) (normA Q x 1)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) (normG Q x 0) (normG Q x 3) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hloc := singData_two03_cert h hT x hx
  obtain ⟨hαx, hAx, hgx⟩ := hx
  have hev (q : Fin 4) := eval_clearedGradX Q (lagW3 q) x hαx
  have hgz (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) : normG Q x q = 0 := by
    have hev' := hev q
    rw [hq, map_zero] at hev'
    have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hev'.symm).resolve_left (pow_ne_zero _ hαx)
    simp [normG, hp0]
  have hgn (q : Fin 4) (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) : normG Q x q ≠ 0 := by
    rw [hev q] at hq
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hAx
  have hg1 : normG Q x 1 = 0 :=
    hgz 1 (by by_contra hne; exact absurd ((hT 1).mp hne) (by decide))
  have hg2 : normG Q x 2 = 0 :=
    hgz 2 (by by_contra hne; exact absurd ((hT 2).mp hne) (by decide))
  have hg0 : normG Q x 0 ≠ 0 := hgn 0 (hgx 0 (by decide))
  have hg3 : normG Q x 3 ≠ 0 := hgn 3 (hgx 3 (by decide))
  have hsum : normC Q x 0 + normC Q x 1 + normC Q x 2 + normC Q x 3 = 0 :=
    sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx
  rcases s03_good_of_locus hloc hg0 hg3 hsum with hexc | ⟨S, honto, hfull⟩
  · exact hexc
  · exfalso
    have hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
        tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η :=
      tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)
    rw [cagVec_eq_s03Nu _ _ _ hg1 hg2] at hG
    have hα' : eval ![x 1, x 2, x 3] (allDegAlpha Q) ≠ 0 := by
      rwa [show ![x 1, x 2, x 3] = midTriple x from by funext i; fin_cases i <;> rfl]
    have hN' : eval ![x 0, x 1, x 2, x 3] (allDegA Q) ≠ 0 := by
      rwa [show ![x 0, x 1, x 2, x 3] = x from by funext i; fin_cases i <;> rfl]
    exact false_of_s03_noInv h.hS2Z hα' hN' hG honto hfull

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
