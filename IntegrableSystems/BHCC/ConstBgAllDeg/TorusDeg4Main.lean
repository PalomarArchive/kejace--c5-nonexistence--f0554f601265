module

public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartG
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartH1
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartH2
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartH3
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartH4
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartH5
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLa
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLb
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLc
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLd
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLg
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLh
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartE1
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartE2
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartLf
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartPT0
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartPT1
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartPT2
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartPT3
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartPT4
public import IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4.ChartPT5

/-!
# Complete All-Torus Degree-4 Injectivity Theorem (`TorusDeg4Main`)

Combines our exact 21-chart pure-kernel stratification cover (modulo `Fin.rev` coordinate reversal)
across the ENTIRE nonzero Segre 4-torus `(Kˣ)⁴` (including all 16 sign corners!):
- 3D generic chart: `ChartG`
- 5 2D hyperplanes: `ChartH1..ChartH5` (`+ Fin.rev`)
- 9 1D lines: `ChartLa..ChartLd, ChartLg, ChartLh` (Condition 1 alone) + `ChartE1, ChartE2, ChartLf` (+1..4 `polar4YRow` kills)
- 6 0D rays: `ChartPT0..ChartPT3` (+1..8 `polar4YRow` kills) + `ChartPT4, ChartPT5` (Condition 1 alone)

Proves unconditionally over EVERY field `K` of characteristic zero:
`torus_deg4_eq_zero`: for EVERY `r : Fin 4 → K` with `∀ i, r i ≠ 0` and EVERY homogeneous
degree-4 multiaffine `F`, `∀ e face, consecDefect r F e face = 0 → F = 0`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstBgAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open IntegrableSystems.BHCC.ConstBgAllDeg.TorusDeg4
open CubeType.TropicalCross CubeType.JetCert

section Helpers

variable {K : Type*} [Field K] [CharZero K]

private def env1 (x0 : K) : ℕ → K
  | 0 => x0
  | _ => 0

private def env2 (x0 x1 : K) : ℕ → K
  | 0 => x0
  | 1 => x1
  | _ => 0

private def env3 (x0 x1 x2 : K) : ℕ → K
  | 0 => x0
  | 1 => x1
  | 2 => x2
  | _ => 0

private theorem fpoly_eval_const (n : ℤ) (c : ℕ → K) :
    FPoly.eval [(n, [])] c = (n : K) := by
  simp [FPoly.eval, FMono.eval]

private theorem fpoly_eval_var (i : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1)])] c = c i := by
  simp [FPoly.eval, FMono.eval]

private theorem fpoly_eval_neg_var (i : ℕ) (c : ℕ → K) :
    FPoly.eval [(-1, [(i, 1)])] c = -c i := by
  simp [FPoly.eval, FMono.eval]

private theorem fpoly_eval_mul2 (i j : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1), (j, 1)])] c = c i * c j := by
  simp [FPoly.eval, FMono.eval]

private theorem eval_fpoly_sub_one (i : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1)]), (-1, [])] c = c i - 1 := by
  simp [FPoly.eval, FMono.eval]; ring

private theorem eval_fpoly_add_one (i : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1)]), (1, [])] c = c i + 1 := by
  simp [FPoly.eval, FMono.eval]

private theorem eval_fpoly_sub_vars (i j : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1)]), (-1, [(j, 1)])] c = c i - c j := by
  simp [FPoly.eval, FMono.eval]; ring

private theorem eval_fpoly_add_vars (i j : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1)]), (1, [(j, 1)])] c = c i + c j := by
  simp [FPoly.eval, FMono.eval]

private theorem eval_fpoly_mul_sub_one (i j : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1), (j, 1)]), (-1, [])] c = c i * c j - 1 := by
  simp [FPoly.eval, FMono.eval]; ring

private theorem eval_fpoly_mul_add_one (i j : ℕ) (c : ℕ → K) :
    FPoly.eval [(1, [(i, 1), (j, 1)]), (1, [])] c = c i * c j + 1 := by
  simp [FPoly.eval, FMono.eval]

/-! ## Level 0: All 8 ratio-sign rays (`r i / r 2 ∈ {1, -1}`) -/

private theorem deg4_of_ratio_signs {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = r 2 ∨ r 0 = -r 2)
    (h1 : r 1 = r 2 ∨ r 1 = -r 2)
    (h3 : r 3 = r 2 ∨ r 3 = -r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    F = 0 := by
  have hs : (r 2)⁻¹ ≠ 0 := inv_ne_zero (hr 2)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h3 with h3 | h3
  · -- (1, 1, 1, 1): PT0
    refine ChartPT0.chartPT0_eq_zero hr hs (c := env1 (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartPT0.rSymRatio, FPoly.eval, FMono.eval, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;> simp [ChartPT0.rSymFull, env1, FPoly.eval, FMono.eval, h0, h1, h3]
    · intro g hg; simp only [ChartPT0.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simpa [env1, FPoly.eval, FMono.eval] using hr 2
  · -- (1, 1, 1, -1): PT1
    refine ChartPT1.chartPT1_eq_zero hr hs (c := env1 (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartPT1.rSymRatio, FPoly.eval, FMono.eval, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;> simp [ChartPT1.rSymFull, env1, FPoly.eval, FMono.eval, h0, h1, h3]
    · intro g hg; simp only [ChartPT1.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simpa [env1, FPoly.eval, FMono.eval] using hr 2
  · -- (1, -1, 1, 1): PT4
    refine ChartPT4.chartPT4_eq_zero hr hs (c := fun _ ↦ 0) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartPT4.rSymRatio, FPoly.eval, FMono.eval, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp [ChartPT4.guards] at hg
  · -- (1, -1, 1, -1): PT2
    refine ChartPT2.chartPT2_eq_zero hr hs (c := env1 (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartPT2.rSymRatio, FPoly.eval, FMono.eval, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;> simp [ChartPT2.rSymFull, env1, FPoly.eval, FMono.eval, h0, h1, h3]
    · intro g hg; simp only [ChartPT2.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simpa [env1, FPoly.eval, FMono.eval] using hr 2
  · -- (-1, 1, 1, 1): Fin.rev -> (1, 1, 1, -1) = PT1!
    refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
    refine ChartPT1.chartPT1_eq_zero (fun j ↦ hr j.rev) (inv_ne_zero (hr 1)) (c := env1 (r 2)) ?_ ?_ ?_ hF' hdef'
    · intro i; fin_cases i <;>
        simp [ChartPT1.rSymRatio, FPoly.eval, FMono.eval, Fin.rev, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;>
        simp [ChartPT1.rSymFull, env1, FPoly.eval, FMono.eval, Fin.rev, h0, h1, h3]
    · intro g hg; simp only [ChartPT1.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simpa [env1, FPoly.eval, FMono.eval] using hr 2
  · -- (-1, 1, 1, -1): PT5
    refine ChartPT5.chartPT5_eq_zero hr hs (c := fun _ ↦ 0) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartPT5.rSymRatio, FPoly.eval, FMono.eval, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp [ChartPT5.guards] at hg
  · -- (-1, -1, 1, 1): PT3
    refine ChartPT3.chartPT3_eq_zero hr hs (c := env1 (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartPT3.rSymRatio, FPoly.eval, FMono.eval, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;> simp [ChartPT3.rSymFull, env1, FPoly.eval, FMono.eval, h0, h1, h3]
    · intro g hg; simp only [ChartPT3.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      subst hg; simpa [env1, FPoly.eval, FMono.eval] using hr 2
  · -- (-1, -1, 1, -1): Fin.rev -> (-1, 1, -1, -1) = (-1)*(1, -1, 1, 1) = PT4!
    refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
    refine ChartPT4.chartPT4_eq_zero (fun j ↦ hr j.rev) (inv_ne_zero (hr 1)) (c := fun _ ↦ 0) ?_ ?_ hF' hdef'
    · intro i; fin_cases i <;>
        simp [ChartPT4.rSymRatio, FPoly.eval, FMono.eval, Fin.rev, h0, h1, h3, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp [ChartPT4.guards] at hg

/-! ## Level 1: The 9 1D lines (`La..Ld, Lg, Lh` + `E1, E2, Lf`) -/

private theorem deg4_La {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h01 : r 0 = r 1) (h31 : r 3 = r 1)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h1 : r 1 = r 2 ∨ r 1 = -r 2
  · exact deg4_of_ratio_signs hr (h01.symm ▸ h1) h1 (h31.symm ▸ h1) hF hdef
  · push Not at h1
    set t := (r 2)⁻¹ * r 1
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h1.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h1.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLa.chartLa_eq_zero hr (inv_ne_zero (hr 2)) (c := env1 t) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLa.rSymRatio, env1, FPoly.eval, FMono.eval, t, h01, h31, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp only [ChartLa.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env1]; exact ht0
      · rw [eval_fpoly_sub_one]; dsimp only [env1]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env1]; exact htp1

private theorem deg4_Lb {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = -r 2) (h1 : r 1 = -r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h3 : r 3 = r 2 ∨ r 3 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inr h0) (Or.inr h1) h3 hF hdef
  · push Not at h3
    set t := (r 2)⁻¹ * r 3
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h3.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h3.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLb.chartLb_eq_zero hr (inv_ne_zero (hr 2)) (c := env1 t) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLb.rSymRatio, env1, FPoly.eval, FMono.eval, t, h0, h1, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp only [ChartLb.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env1]; exact ht0
      · rw [eval_fpoly_sub_one]; dsimp only [env1]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env1]; exact htp1

private theorem deg4_Lc {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = -r 2) (h1 : r 1 = r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h3 : r 3 = r 2 ∨ r 3 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inr h0) (Or.inl h1) h3 hF hdef
  · push Not at h3
    set t := (r 2)⁻¹ * r 3
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h3.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h3.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLc.chartLc_eq_zero hr (inv_ne_zero (hr 2)) (c := env1 t) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLc.rSymRatio, env1, FPoly.eval, FMono.eval, t, h0, h1, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp only [ChartLc.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env1]; exact ht0
      · rw [eval_fpoly_sub_one]; dsimp only [env1]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env1]; exact htp1
      · simp [FPoly.eval, FMono.eval]

private theorem deg4_Ld {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = r 2) (h1 : r 1 = -r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h3 : r 3 = r 2 ∨ r 3 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inl h0) (Or.inr h1) h3 hF hdef
  · push Not at h3
    set t := (r 2)⁻¹ * r 3
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h3.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h3.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLd.chartLd_eq_zero hr (inv_ne_zero (hr 2)) (c := env1 t) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLd.rSymRatio, env1, FPoly.eval, FMono.eval, t, h0, h1, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp only [ChartLd.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env1]; exact ht0
      · rw [eval_fpoly_sub_one]; dsimp only [env1]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env1]; exact htp1

private theorem deg4_Lg {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = -r 2) (h3 : r 3 = r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h1 : r 1 = r 2 ∨ r 1 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inr h0) h1 (Or.inl h3) hF hdef
  · push Not at h1
    set t := (r 2)⁻¹ * r 1
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h1.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h1.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLg.chartLg_eq_zero hr (inv_ne_zero (hr 2)) (c := env1 t) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLg.rSymRatio, env1, FPoly.eval, FMono.eval, t, h0, h3, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp only [ChartLg.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env1]; exact ht0
      · rw [eval_fpoly_sub_one]; dsimp only [env1]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env1]; exact htp1

private theorem deg4_Lh {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = -r 2) (h13 : r 1 = r 3)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h1 : r 1 = r 2 ∨ r 1 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inr h0) h1 (h13 ▸ h1) hF hdef
  · push Not at h1
    set t := (r 2)⁻¹ * r 1
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h1.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h1.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLh.chartLh_eq_zero hr (inv_ne_zero (hr 2)) (c := env1 t) ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLh.rSymRatio, env1, FPoly.eval, FMono.eval, t, h0, h13, inv_mul_cancel₀ (hr 2)]
    · intro g hg; simp only [ChartLh.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env1]; exact ht0
      · rw [eval_fpoly_sub_one]; dsimp only [env1]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env1]; exact htp1

private theorem deg4_E1 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = r 2) (h1 : r 1 = r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h3 : r 3 = r 2 ∨ r 3 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inl h0) (Or.inl h1) h3 hF hdef
  · push Not at h3
    set t := (r 2)⁻¹ * r 3
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h3.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h3.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartE1.chartE1_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 t (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartE1.rSymRatio, env2, FPoly.eval, FMono.eval, t, h0, h1, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;>
        (simp [ChartE1.rSymFull, env2, FPoly.eval, FMono.eval, t, h0, h1]; try (field_simp [hr 2]))
    · intro g hg; simp only [ChartE1.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env2]; exact ht0
      · rw [fpoly_eval_var]; dsimp only [env2]; exact hr 2
      · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env2]; exact htp1

private theorem deg4_E2 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h01 : r 0 = r 1) (h3 : r 3 = r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h1 : r 1 = r 2 ∨ r 1 = -r 2
  · exact deg4_of_ratio_signs hr (h01.symm ▸ h1) h1 (Or.inl h3) hF hdef
  · push Not at h1
    set t := (r 2)⁻¹ * r 1
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h1.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h1.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartE2.chartE2_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 t (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartE2.rSymRatio, env2, FPoly.eval, FMono.eval, t, h01, h3, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;>
        (simp [ChartE2.rSymFull, env2, FPoly.eval, FMono.eval, t, h01, h3]; try (field_simp [hr 2]))
    · intro g hg; simp only [ChartE2.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env2]; exact ht0
      · rw [fpoly_eval_var]; dsimp only [env2]; exact hr 2
      · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env2]; exact htp1

private theorem deg4_Lf {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h0 : r 0 = r 2) (h13 : r 1 = r 3)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases h1 : r 1 = r 2 ∨ r 1 = -r 2
  · exact deg4_of_ratio_signs hr (Or.inl h0) h1 (h13 ▸ h1) hF hdef
  · push Not at h1
    set t := (r 2)⁻¹ * r 1
    have ht0 : t ≠ 0 := mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
    have htm1 : t - 1 ≠ 0 := fun h ↦ h1.1 (by
      have := congrArg (r 2 * ·) (sub_eq_zero.mp h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_one] at this; exact this)
    have htp1 : t + 1 ≠ 0 := fun h ↦ h1.2 (by
      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left h); simp only [t, ← mul_assoc, mul_inv_cancel₀ (hr 2), one_mul, mul_neg, mul_one] at this; exact this)
    refine ChartLf.chartLf_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 t (r 2)) ?_ ?_ ?_ hF hdef
    · intro i; fin_cases i <;> simp [ChartLf.rSymRatio, env2, FPoly.eval, FMono.eval, t, h0, h13, inv_mul_cancel₀ (hr 2)]
    · intro i; fin_cases i <;>
        (simp [ChartLf.rSymFull, env2, FPoly.eval, FMono.eval, t, h0, h13]; try (field_simp [hr 2]))
    · intro g hg; simp only [ChartLf.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · rw [fpoly_eval_var]; dsimp only [env2]; exact ht0
      · rw [fpoly_eval_var]; dsimp only [env2]; exact hr 2
      · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact htm1
      · rw [eval_fpoly_add_one]; dsimp only [env2]; exact htp1

/-! ## Level 2: The 5 2D hyperplanes (`H1..H5`) -/

private theorem ne_sub_of_ne_mul {u x y : K} (hu : u ≠ 0) (h : x ≠ y) : u⁻¹ * x - u⁻¹ * y ≠ 0 := by
  intro heq
  apply h
  have := congrArg (u * ·) (sub_eq_zero.mp heq)
  simpa [← mul_assoc, mul_inv_cancel₀ hu] using this

private theorem ne_sub_one_of_ne {u x : K} (hu : u ≠ 0) (h : x ≠ u) : u⁻¹ * x - 1 ≠ 0 := by
  intro heq
  apply h
  have := congrArg (u * ·) (sub_eq_zero.mp heq)
  simpa [← mul_assoc, mul_inv_cancel₀ hu] using this

private theorem ne_add_one_of_ne_neg {u x : K} (hu : u ≠ 0) (h : x ≠ -u) : u⁻¹ * x + 1 ≠ 0 := by
  intro heq
  apply h
  have := congrArg (u * ·) (eq_neg_of_add_eq_zero_left heq)
  simpa [← mul_assoc, mul_inv_cancel₀ hu] using this

private theorem deg4_H1 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h01 : r 0 = r 1)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases ha1 : r 1 = r 2
  · exact deg4_E1 hr (h01.trans ha1) ha1 hF hdef
  · by_cases hb1 : r 3 = r 2
    · exact deg4_E2 hr h01 hb1 hF hdef
    · by_cases hab : r 1 = r 3
      · exact deg4_La hr h01 hab.symm hF hdef
      · by_cases ham1 : r 1 = -r 2
        · exact deg4_Lb hr (h01.trans ham1) ham1 hF hdef
        · set a := (r 2)⁻¹ * r 1
          set b := (r 2)⁻¹ * r 3
          refine ChartH1.chartH1_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 a b) ?_ ?_ hF hdef
          · intro i; fin_cases i <;> simp [ChartH1.rSymRatio, env2, FPoly.eval, FMono.eval, a, b, h01, inv_mul_cancel₀ (hr 2)]
          · intro g hg; simp only [ChartH1.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) ha1
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) hb1
            · rw [eval_fpoly_sub_vars]; dsimp only [env2]; exact ne_sub_of_ne_mul (hr 2) hab
            · rw [eval_fpoly_add_one]; dsimp only [env2]; exact ne_add_one_of_ne_neg (hr 2) ham1
            · simp [FPoly.eval, FMono.eval]

private theorem deg4_H2 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h12 : r 1 = r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases ha1 : r 0 = r 2
  · exact deg4_E1 hr ha1 h12 hF hdef
  · by_cases hb1 : r 3 = r 2
    · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
      exact deg4_E1 (fun j ↦ hr j.rev) (by simpa [Fin.rev] using hb1.trans h12.symm) (by simpa [Fin.rev] using h12.symm) hF' hdef'
    · by_cases ham1 : r 0 = -r 2
      · exact deg4_Lc hr ham1 h12 hF hdef
      · set a := (r 2)⁻¹ * r 0
        set b := (r 2)⁻¹ * r 3
        refine ChartH2.chartH2_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 a b) ?_ ?_ hF hdef
        · intro i; fin_cases i <;> simp [ChartH2.rSymRatio, env2, FPoly.eval, FMono.eval, a, b, h12, inv_mul_cancel₀ (hr 2)]
        · intro g hg; simp only [ChartH2.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 0)
          · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
          · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) ha1
          · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) hb1
          · rw [eval_fpoly_add_one]; dsimp only [env2]; exact ne_add_one_of_ne_neg (hr 2) ham1
          · simp [FPoly.eval, FMono.eval]

private theorem deg4_H3 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h12 : r 1 = -r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases ha1 : r 0 = r 2
  · exact deg4_Ld hr ha1 h12 hF hdef
  · by_cases ham1 : r 0 = -r 2
    · exact deg4_Lb hr ham1 h12 hF hdef
    · by_cases hb1 : r 3 = r 2
      · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
        exact deg4_Lb (fun j ↦ hr j.rev)
          (by change r 3 = -r 1; rw [hb1, h12, neg_neg])
          (by change r 2 = -r 1; rw [h12, neg_neg]) hF' hdef'
      · by_cases hbm1 : r 3 = -r 2
        · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
          exact deg4_Ld (fun j ↦ hr j.rev)
            (by change r 3 = r 1; rw [hbm1, h12])
            (by change r 2 = -r 1; rw [h12, neg_neg]) hF' hdef'
        · set a := (r 2)⁻¹ * r 0
          set b := (r 2)⁻¹ * r 3
          refine ChartH3.chartH3_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 a b) ?_ ?_ hF hdef
          · intro i; fin_cases i <;> simp [ChartH3.rSymRatio, env2, FPoly.eval, FMono.eval, a, b, h12, inv_mul_cancel₀ (hr 2)]
          · intro g hg; simp only [ChartH3.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 0)
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) ha1
            · rw [eval_fpoly_add_one]; dsimp only [env2]; exact ne_add_one_of_ne_neg (hr 2) ham1
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) hb1
            · rw [eval_fpoly_add_one]; dsimp only [env2]; exact ne_add_one_of_ne_neg (hr 2) hbm1
            · simp [FPoly.eval, FMono.eval]

private theorem deg4_H4 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h02 : r 0 = r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases ha1 : r 1 = r 2
  · exact deg4_E1 hr h02 ha1 hF hdef
  · by_cases hb1 : r 3 = r 2
    · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
      exact deg4_La (fun j ↦ hr j.rev)
        (by change r 3 = r 2; exact hb1)
        (by change r 0 = r 2; exact h02) hF' hdef'
    · by_cases hab : r 1 = r 3
      · exact deg4_Lf hr h02 hab hF hdef
      · by_cases ham1 : r 1 = -r 2
        · exact deg4_Ld hr h02 ham1 hF hdef
        · set a := (r 2)⁻¹ * r 1
          set b := (r 2)⁻¹ * r 3
          refine ChartH4.chartH4_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 a b) ?_ ?_ hF hdef
          · intro i; fin_cases i <;> simp [ChartH4.rSymRatio, env2, FPoly.eval, FMono.eval, a, b, h02, inv_mul_cancel₀ (hr 2)]
          · intro g hg; simp only [ChartH4.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) ha1
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) hb1
            · rw [eval_fpoly_sub_vars]; dsimp only [env2]; exact ne_sub_of_ne_mul (hr 2) hab
            · rw [eval_fpoly_add_one]; dsimp only [env2]; exact ne_add_one_of_ne_neg (hr 2) ham1
            · simp [FPoly.eval, FMono.eval]

private theorem deg4_H5 {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (h02 : r 0 = -r 2)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) : F = 0 := by
  by_cases ha1 : r 1 = r 2
  · exact deg4_Lc hr h02 ha1 hF hdef
  · by_cases ham1 : r 1 = -r 2
    · exact deg4_Lb hr h02 ham1 hF hdef
    · by_cases hb1 : r 3 = r 2
      · exact deg4_Lg hr h02 hb1 hF hdef
      · by_cases hab : r 1 = r 3
        · exact deg4_Lh hr h02 hab hF hdef
        · set a := (r 2)⁻¹ * r 1
          set b := (r 2)⁻¹ * r 3
          refine ChartH5.chartH5_eq_zero hr (inv_ne_zero (hr 2)) (c := env2 a b) ?_ ?_ hF hdef
          · intro i; fin_cases i <;> simp [ChartH5.rSymRatio, env2, FPoly.eval, FMono.eval, a, b, h02, inv_mul_cancel₀ (hr 2)]
          · intro g hg; simp only [ChartH5.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
            · rw [fpoly_eval_var]; dsimp only [env2]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) ha1
            · rw [eval_fpoly_add_one]; dsimp only [env2]; exact ne_add_one_of_ne_neg (hr 2) ham1
            · rw [eval_fpoly_sub_one]; dsimp only [env2]; exact ne_sub_one_of_ne (hr 2) hb1
            · simp [FPoly.eval, FMono.eval]
            · rw [eval_fpoly_sub_vars]; dsimp only [env2]; exact ne_sub_of_ne_mul (hr 2) hab

end Helpers

/-! ## Level 3: Master All-Torus Degree-4 Injectivity Theorem -/

/-- **Complete All-Torus Degree-4 Injectivity Theorem:**
Over ANY field `K` of characteristic zero and at EVERY nonzero Segre gradient `r ∈ (Kˣ)⁴`
(including all 16 sign corners!), any homogeneous degree-4 multiaffine polynomial `F` satisfying
`consecDefect r F e face = 0` for all `e, face` is identically zero! -/
theorem torus_deg4_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart 4 F = F)
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0) :
    F = 0 := by
  by_cases h01 : r 0 = r 1
  · exact deg4_H1 hr h01 hF hdef
  · by_cases h32 : r 3 = r 2
    · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
      exact deg4_H1 (fun j ↦ hr j.rev) (by change r 3 = r 2; exact h32) hF' hdef'
    · by_cases h12 : r 1 = r 2
      · exact deg4_H2 hr h12 hF hdef
      · by_cases h1m2 : r 1 = -r 2
        · exact deg4_H3 hr h1m2 hF hdef
        · by_cases h02 : r 0 = r 2
          · exact deg4_H4 hr h02 hF hdef
          · by_cases h13 : r 1 = r 3
            · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
              exact deg4_H4 (fun j ↦ hr j.rev) (by change r 3 = r 1; exact h13.symm) hF' hdef'
            · by_cases h0m2 : r 0 = -r 2
              · exact deg4_H5 hr h0m2 hF hdef
              · by_cases h1m3 : r 1 = -r 3
                · refine torus_deg4_of_rev hF hdef fun F' hF' hdef' ↦ ?_
                  exact deg4_H5 (fun j ↦ hr j.rev) (by change r 3 = -r 1; rw [h1m3, neg_neg]) hF' hdef'
                · set l0 := (r 1)⁻¹ * r 0
                  set l1 := (r 2)⁻¹ * r 1
                  set l3 := (r 2)⁻¹ * r 3
                  have hl01 : l0 * l1 = (r 2)⁻¹ * r 0 := by
                    simp only [l0, l1]
                    calc (r 1)⁻¹ * r 0 * ((r 2)⁻¹ * r 1)
                        = ((r 1)⁻¹ * r 1) * ((r 2)⁻¹ * r 0) := by ring
                      _ = (r 2)⁻¹ * r 0 := by rw [inv_mul_cancel₀ (hr 1), one_mul]
                  refine ChartG.chartG_eq_zero hr (inv_ne_zero (hr 2)) (c := env3 l0 l1 l3) ?_ ?_ hF hdef
                  · intro i; fin_cases i
                    · simp [ChartG.rSymRatio, env3, FPoly.eval, FMono.eval, hl01]
                    · simp [ChartG.rSymRatio, env3, FPoly.eval, FMono.eval, l1]
                    · simp [ChartG.rSymRatio, env3, FPoly.eval, FMono.eval, inv_mul_cancel₀ (hr 2)]
                    · simp [ChartG.rSymRatio, env3, FPoly.eval, FMono.eval, l3]
                  · intro g hg; simp only [ChartG.guards, List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · rw [fpoly_eval_var]; dsimp only [env3]; exact mul_ne_zero (inv_ne_zero (hr 1)) (hr 0)
                    · rw [fpoly_eval_var]; dsimp only [env3]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 1)
                    · rw [fpoly_eval_var]; dsimp only [env3]; exact mul_ne_zero (inv_ne_zero (hr 2)) (hr 3)
                    · rw [eval_fpoly_sub_one]; dsimp only [env3]; exact ne_sub_one_of_ne (hr 1) h01
                    · rw [eval_fpoly_sub_one]; dsimp only [env3]; exact ne_sub_one_of_ne (hr 2) h12
                    · rw [eval_fpoly_sub_one]; dsimp only [env3]; exact ne_sub_one_of_ne (hr 2) h32
                    · rw [eval_fpoly_mul_sub_one]; change l0 * l1 - 1 ≠ 0; rw [hl01]; exact ne_sub_one_of_ne (hr 2) h02
                    · rw [eval_fpoly_sub_vars]; dsimp only [env3]; exact ne_sub_of_ne_mul (hr 2) h13
                    · rw [eval_fpoly_add_one]; dsimp only [env3]; exact ne_add_one_of_ne_neg (hr 2) h1m2
                    · rw [eval_fpoly_mul_add_one]; change l0 * l1 + 1 ≠ 0; rw [hl01]; exact ne_add_one_of_ne_neg (hr 2) h0m2
                    · rw [eval_fpoly_add_vars]
                      intro hsum; apply h1m3
                      have := congrArg (r 2 * ·) (eq_neg_of_add_eq_zero_left hsum)
                      simpa [env3, l1, l3, ← mul_assoc, mul_inv_cancel₀ (hr 2)] using this

end IntegrableSystems.BHCC.ConstBgAllDeg
