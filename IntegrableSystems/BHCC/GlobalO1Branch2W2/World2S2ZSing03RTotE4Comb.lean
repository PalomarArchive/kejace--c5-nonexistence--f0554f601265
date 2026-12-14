/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03Dual
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotE7Comb

/-!
# Sing cell `{0,3}`: the total relation of type `E4` forces `Dr = 0` (`World2S2ZSing03RTotE4Comb`)

For a polynomial `D` on `Vertex 4`, homogeneous of degree `r ≥ 1`, independent of the bottom and
top slots and invariant under the `midProf` translations, the relation (R-tot) of type `E4`,

  `D(z 1) = D(z 3)` for every `η` (`z m = lowEta η m`),

together with `[X (singV 0) ^ r] D = 0` forces `D = 0` (`rt4_eq_zero`).

Proof. For `f` with `f top = 0`, the point `η = rt4Eta f` (the pattern `f` on the bits other than
bit `1`, which is `false`) has `z 1 = f` and `z 3 = rt4T f`, where
`rt4T f v = [v 1 = false] f (v 0, v 2, false, v 3)`. Applying this twice,
`D(f) = D(rt4T (rt4T f))`, and `rt4T (rt4T f)` is `f` cut down to the four vertices with
`v 1 = v 2 = false` (`bot`, `singV 0`, `singV 3`, `w2V 3`). A `midProf` translation moves the values
at `singV 3` and `w2V 3` to `0`; cutting down again and dropping the bottom value gives
`D(f) = D((f (singV 0) - f (singV 3)) • e_{singV 0}) = (f (singV 0) - f (singV 3)) ^ r * [X (singV 0) ^ r] D = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- The positions of `Vertex 5` other than `1`. -/
def rt4Idx : Fin 4 → Fin 5 := ![0, 2, 3, 4]

/-- Drop bit `1` of a vertex of `Vertex 5`. -/
def rt4P (u : Vertex 5) : Vertex 4 := fun i ↦ u (rt4Idx i)

/-- `(v 0, v 2, false, v 3)`. -/
def rt4R (v : Vertex 4) : Vertex 4 := ![v 0, v 2, false, v 3]

/-- The point of `Vertex 5` with pattern `f` on the bits other than `1`, bit `1` being `false`. -/
def rt4Eta (f : Vertex 4 → K) (u : Vertex 5) : K := if u 1 = false then f (rt4P u) else 0

/-- `rt4T f v = [v 1 = false] f (v 0, v 2, false, v 3)`. -/
def rt4T (f : Vertex 4 → K) (v : Vertex 4) : K := if v 1 = false then f (rt4R v) else 0

theorem rt4_ins1 : ∀ v : Vertex 4,
    (Fin.insertNth (1 : Fin 5) false v : Vertex 5) 1 = false ∧
      rt4P (Fin.insertNth (1 : Fin 5) false v) = v := by decide

theorem rt4_ins3 : ∀ v : Vertex 4,
    (Fin.insertNth (3 : Fin 5) false v : Vertex 5) 1 = v 1 ∧
      rt4P (Fin.insertNth (3 : Fin 5) false v) = rt4R v := by decide

theorem lowEta_rt4Eta_one {f : Vertex 4 → K} (hf : f top4V = 0) : lowEta (rt4Eta f) 1 = f := by
  funext v
  unfold lowEta rt4Eta
  by_cases hv : v = top4V
  · rw [if_pos hv, hv, hf]
  · rw [if_neg hv, if_pos (rt4_ins1 v).1, (rt4_ins1 v).2]

theorem lowEta_rt4Eta_three (f : Vertex 4 → K) : lowEta (rt4Eta f) 3 = rt4T f := by
  funext v
  unfold lowEta rt4Eta rt4T
  by_cases hv : v = top4V
  · rw [if_pos hv, hv, if_neg (by decide)]
  · rw [if_neg hv, (rt4_ins3 v).1, (rt4_ins3 v).2]

theorem rt4T_top (f : Vertex 4 → K) : rt4T f top4V = 0 := by
  unfold rt4T; rw [if_neg (by decide)]

theorem rt4TT (F : Vertex 4 → K) (v : Vertex 4) :
    rt4T (rt4T F) v = if v 1 = false ∧ v 2 = false then F v else 0 := by
  have h1 : ∀ v : Vertex 4, rt4R v 1 = v 2 := by decide
  have h2 : ∀ v : Vertex 4, v 1 = false → v 2 = false → rt4R (rt4R v) = v := by decide
  unfold rt4T
  rw [h1 v]
  by_cases a : v 1 = false
  · by_cases b : v 2 = false
    · rw [if_pos a, if_pos b, h2 v a b, if_pos ⟨a, b⟩]
    · rw [if_pos a, if_neg b, if_neg (fun h ↦ b h.2)]
  · rw [if_neg a, if_neg (fun h ↦ a h.1)]

theorem eval_update_of_degreeOf_eq_zero_RT {D : MvPolynomial (Vertex 4) K} {a : Vertex 4}
    (h : D.degreeOf a = 0) (w : Vertex 4 → K) (c : K) :
    eval (Function.update w a c) D = eval w D := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v = a
  · subst hv
    rw [Nat.eq_zero_of_le_zero ((monomial_le_degreeOf v hs).trans_eq h), pow_zero, pow_zero]
  · rw [Function.update_of_ne hv]

theorem eval_pi_single_of_isHomogeneous_RT {D : MvPolynomial (Vertex 4) K} {r : ℕ}
    (hD : D.IsHomogeneous r) (hr : r ≠ 0) (a : Vertex 4) :
    eval (Pi.single a (1 : K)) D = D.coeff (Finsupp.single a r) := by
  classical
  rw [MvPolynomial.eval_eq]
  have hterm : ∀ s ∈ D.support,
      D.coeff s * ∏ v ∈ s.support, (Pi.single a (1 : K) : Vertex 4 → K) v ^ s v =
        if s = Finsupp.single a r then D.coeff (Finsupp.single a r) else 0 := by
    intro s hs
    by_cases hsr : s = Finsupp.single a r
    · subst hsr; simp [Finsupp.support_single_ne_zero _ hr]
    · rw [if_neg hsr]
      have hex : ∃ v ∈ s.support, v ≠ a := by
        by_contra hall
        push Not at hall
        have hdeg : s.sum (fun _ e ↦ e) = r := by
          simpa [Finsupp.weight_apply] using hD (mem_support_iff.mp hs)
        apply hsr
        ext v
        by_cases hv : v = a
        · subst hv
          rw [Finsupp.single_eq_same, ← hdeg, Finsupp.sum,
            Finset.sum_eq_single v (fun b hb hne ↦ absurd (hall b hb) hne)
              (fun hn ↦ Finsupp.notMem_support_iff.mp hn)]
        · rw [Finsupp.single_eq_of_ne hv]
          by_contra hne
          exact hv (hall v (Finsupp.mem_support_iff.mpr hne))
      obtain ⟨v, hv, hne⟩ := hex
      rw [Finset.prod_eq_zero hv (by simp [Pi.single_eq_of_ne hne,
        zero_pow (Finsupp.mem_support_iff.mp hv)]), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : Finsupp.single a r ∈ D.support
  · rw [Finset.sum_eq_single (Finsupp.single a r)]
    · simp
    · intro s _ hne; simp [hne]
    · intro h'; exact absurd hmem h'
  · rw [Finset.sum_eq_zero (fun s hs ↦ if_neg (fun (h' : s = Finsupp.single a r) ↦ hmem (h' ▸ hs))),
      notMem_support_iff.mp hmem]

private theorem rt4_cases : ∀ v : Vertex 4, v = bot4V ∨ v = singV 0 ∨ v = singV 3 ∨ v = w2V 3 ∨
    ¬(v 1 = false ∧ v 2 = false) := by decide

/-- **(R-tot) of type `E4` forces `D = 0`.** -/
theorem rt4_eq_zero [CharZero K] {D : MvPolynomial (Vertex 4) K} {r : ℕ}
    (hD : D.IsHomogeneous r) (hr : r ≠ 0)
    (hbot : D.degreeOf bot4V = 0) (htop : D.degreeOf top4V = 0)
    (htrans : ∀ (δ : Fin 3 → K) (w : Vertex 4 → K), eval (w + midProf δ) D = eval w D)
    (hsmul : ∀ (t : K) (w : Vertex 4 → K), eval (t • w) D = t ^ r * eval w D)
    (hrel : ∀ η : Vertex 5 → K, eval (lowEta η 1) D = eval (lowEta η 3) D)
    (hc : D.coeff (Finsupp.single (singV 0) r) = 0) : D = 0 := by
  classical
  -- one step
  have hT : ∀ f : Vertex 4 → K, f top4V = 0 → eval f D = eval (rt4T f) D := by
    intro f hf
    have e := hrel (rt4Eta f)
    rwa [lowEta_rt4Eta_one hf, lowEta_rt4Eta_three] at e
  -- two steps: cut down to `v 1 = v 2 = false`
  have hP : ∀ f : Vertex 4 → K, f top4V = 0 →
      eval f D = eval (fun v ↦ if v 1 = false ∧ v 2 = false then f v else 0) D := by
    intro f hf
    rw [hT f hf, hT (rt4T f) (rt4T_top f)]
    exact congrArg (fun w ↦ eval w D) (funext fun v ↦ rt4TT f v)
  have hmid_top : ∀ δ : Fin 3 → K, midProf δ top4V = 0 := fun δ ↦ by
    simp [midProf, show weightFin5 top4V = 4 by decide]
  have hkill : ∀ f : Vertex 4 → K, f top4V = 0 → eval f D = 0 := by
    intro f hf
    set g : Vertex 4 → K := fun v ↦ if v 1 = false ∧ v 2 = false then f v else 0 with hg
    have hg_top : g top4V = 0 := by simp only [hg]; rw [if_neg (by decide)]
    set δ : Fin 3 → K := ![-f (singV 3), -f (w2V 3), 0] with hδ
    have h1 : eval f D = eval (g + midProf δ) D := by rw [hP f hf, htrans]
    have h2 : eval (g + midProf δ) D =
        eval (fun v ↦ if v 1 = false ∧ v 2 = false then (g + midProf δ) v else 0) D :=
      hP _ (by rw [Pi.add_apply, hg_top, hmid_top, add_zero])
    have h3 : Function.update
        (fun v ↦ if v 1 = false ∧ v 2 = false then (g + midProf δ) v else 0) bot4V 0 =
        (f (singV 0) - f (singV 3)) • (Pi.single (singV 0) (1 : K) : Vertex 4 → K) := by
      funext v
      rcases rt4_cases v with rfl | rfl | rfl | rfl | hv
      · simp [Pi.single_apply, show (bot4V : Vertex 4) ≠ singV 0 by decide]
      · rw [Function.update_of_ne (by decide), if_pos (by decide), Pi.add_apply]
        simp only [hg]
        rw [if_pos (by decide)]
        simp [midProf, hδ, show weightFin5 (singV 0) = 1 by decide]
        ring
      · rw [Function.update_of_ne (by decide), if_pos (by decide), Pi.add_apply]
        simp only [hg]
        rw [if_pos (by decide)]
        simp [midProf, hδ, show weightFin5 (singV 3) = 1 by decide, Pi.single_apply,
          show (singV 3 : Vertex 4) ≠ singV 0 by decide]
      · rw [Function.update_of_ne (by decide), if_pos (by decide), Pi.add_apply]
        simp only [hg]
        rw [if_pos (by decide)]
        simp [midProf, hδ, show weightFin5 (w2V 3) = 2 by decide, Pi.single_apply,
          show (w2V 3 : Vertex 4) ≠ singV 0 by decide]
      · have hb : v ≠ bot4V := fun e ↦ hv (by rw [e]; decide)
        have hs : v ≠ singV 0 := fun e ↦ hv (by rw [e]; decide)
        rw [Function.update_of_ne hb, if_neg hv]
        simp [Pi.single_apply, hs]
    rw [h1, h2, ← eval_update_of_degreeOf_eq_zero_RT hbot _ 0, h3, hsmul,
      eval_pi_single_of_isHomogeneous_RT hD hr, hc, mul_zero]
  refine MvPolynomial.funext fun w ↦ ?_
  rw [← eval_update_of_degreeOf_eq_zero_RT htop w 0, map_zero]
  exact hkill _ (Function.update_self _ _ _)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
