module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Limit

/-!
# World II, stratum `(1,1)`: half of (R1) from the reversed polynomial (lane N11H, step 3)

Lemma 15.1 of `docs/conjectures/o1-branch2-world2.md`, part (i): the gradient `DA = ∇(∂_top P)` at
a layered pole point is supported, off the bottom vertex, on `V₁' = {v : v n₀' = true}`.

* `clearedGradX_eq_zero_of_N1` (kernel-checked): if `N(P) = {n₀}` (`clearedGradY P (lagW3 n) = 0`
  exactly for `n ≠ n₀`), then `clearedGradX P w = 0` for every `w ≠ top` with `w n₀ = true`: the
  gradient of `P` at the lower split profile is supported on `V₀ ∪ {top}` (13.3, first item).
* `layeredGradA_eq_zero_of_rev` (kernel-checked): applied to `REV P = complementPoly P` with
  `N(REV P) = {n₀'}`, at a layered point `(x₀, x₁, x₂, x₃)` whose bottom value `x₀` is the
  bottom solve of `REV P` at two top values `t₁ ≠ t₂` (split-regular for `REV P`), the entries
  `DA w = layeredGradA P x₀ x₁ x₂ x₃ w` vanish for every `w ≠ bot` with `w n₀' = false`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Rev

variable {K : Type*} [Field K]

/-- **The lower split gradient is supported on `V₀ ∪ {top}`.** -/
theorem clearedGradX_eq_zero_of_N1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0) {n₀ : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (w : Vertex 4) (hw : w n₀ = true) (hwt : w ≠ top4V) : clearedGradX P w = 0 := by
  classical
  let u := update w n₀ false
  have hun : u n₀ = false := by simp [u]
  have hupd : update u n₀ true = w := by
    funext i; by_cases hi : i = n₀
    · subst hi; simp [u, hw]
    · simp [u, hi]
  -- `u` has a false bit `n ≠ n₀`
  have hex : ∃ n : Fin 4, n ≠ n₀ ∧ u n = false := by
    by_contra hall; push Not at hall
    apply hwt; funext i
    by_cases hi : i = n₀
    · subst hi; rw [hw]
    · have := hall i hi
      have hui : u i = w i := by simp [u, hi]
      rw [hui] at this
      cases hwi : w i
      · rw [hwi] at this; exact absurd this (by decide)
      · rfl
  obtain ⟨n, hnn, hun'⟩ := hex
  have hYu (x : Fin 4 → K) (hsr : IsSplitRegular P x) : eval (splitProfY P x) (pderiv u P) = 0 := by
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr u n hun'
    rw [(clearedGradY_eq_zero_iff_eval_split hreg (lagW3 n)).mp (hother n hnn) x hsr,
      zero_mul] at hmix
    exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1
  have hprod0 : clearedGradY P (lagW3 n₀) * clearedGradX P w = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
    have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr u n₀ hun
    rw [hupd, hYu x hsr, mul_zero] at hmix
    rw [map_mul, eval_clearedGradY P (lagW3 n₀) x hsr.1 hsr.2.1, eval_clearedGradX P w x hsr.1]
    linear_combination
      -(eval (midTriple x) (allDegAlpha P) ^ (rename Fin.succ (clearedGradX P (lagW3 n₀))).totalDegree *
        eval (midTriple (shift4Val P x)) (allDegAlpha P) ^ (allDegLayerGrad P (lagW3 n₀)).totalDegree *
        eval (midTriple x) (allDegAlpha P) ^ (allDegLayerGrad P w).totalDegree) * hmix
  exact (mul_eq_zero.mp hprod0).resolve_left hn₀

private theorem vc_invol_r (v : Vertex 4) : vertexComplement (vertexComplement v) = v := by
  revert v; decide

private theorem vc_inj_r : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) :=
  Function.LeftInverse.injective vc_invol_r

private theorem weightFin5_vc_r (v : Vertex 4) :
    (weightFin5 (vertexComplement v)).val = 4 - (weightFin5 v).val := by
  unfold weightFin5; simp only; revert v; decide

private theorem eq_top_r (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

/-- The reversed lower split profile at `(t, x₃, x₂, x₁)` is the layered profile
`(x₀, x₁, x₂, x₃, t)` read through the vertex complement, `x₀` the bottom solve. -/
private theorem splitProfX_rev_r (P : MvPolynomial (Vertex 4) K) (t x₀ x₁ x₂ x₃ : K)
    (hx0 : x4Val (complementPoly P) ![t, x₃, x₂, x₁] = x₀) (v : Vertex 4) :
    splitProfX (complementPoly P) ![t, x₃, x₂, x₁] (vertexComplement v) =
      update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) top4V t v := by
  rw [splitProfX_eq_weightFin5, hx0]
  dsimp only
  have hw := weightFin5_vc_r v
  generalize hk : weightFin5 v = k at hw
  have hk' : weightFin5 (vertexComplement v) = ⟨4 - k.val, by omega⟩ := Fin.ext hw
  rw [hk']
  have hle := Cube.CountingCompletion.weight_le v
  have hkv : Cube.weight v = k.val := by rw [← hk]; rfl
  by_cases hvt : v = top4V
  · subst hvt
    have : k = 4 := by rw [← hk]; simp
    subst this; simp
  · rw [update_of_ne hvt]
    fin_cases k
    · have : v = bot4V := by revert v; decide
      subst this; simp [topProfile, (by decide : Cube.weight (bot4V : Vertex 4) = 0)]
    · simp [topProfile, hkv]
    · simp [topProfile, hkv]
    · simp [topProfile, hkv]
    · exact absurd (eq_top_r v hkv) hvt

/-- **(R1), support on `V₁'`.** Let `REV P` have `N(REV P) = {n₀'}`. At a layered point
`W = (x₀, x₁, x₂, x₃)` whose bottom value is the bottom solve of `P` at two different top values
`t₁, t₂` at which `REV P` is split-regular, `DA w = ∂_w(∂_top P)(W) = 0` for every `w ≠ bot` with
`w n₀' = false`. -/
theorem layeredGradA_eq_zero_of_rev [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcR : Consistent5 (polyFn (complementPoly P)))
    (hMAR : IsMultiAffine (complementPoly P))
    (hΔR : allDegDisc (complementPoly P) = 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀' : Fin 4}
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0)
    (x₀ x₁ x₂ x₃ : K) (hx0 : x4Val (complementPoly P) ![0, x₃, x₂, x₁] = x₀)
    {t₁ t₂ : K} (ht : t₁ ≠ t₂)
    (hsr₁ : IsSplitRegular (complementPoly P) ![t₁, x₃, x₂, x₁])
    (hsr₂ : IsSplitRegular (complementPoly P) ![t₂, x₃, x₂, x₁])
    (w : Vertex 4) (hw : w n₀' = false) (hwb : w ≠ bot4V) :
    layeredGradA P x₀ x₁ x₂ x₃ w = 0 := by
  classical
  set W := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW
  have hWt : W top4V = 0 := by rw [hW, topProfile_top4V]
  have hupd0 : update W top4V 0 = W := by rw [← hWt, update_eq_self]
  have hx0' (t : K) : x4Val (complementPoly P) ![t, x₃, x₂, x₁] = x₀ := by
    rw [← hx0]; rfl
  -- the vertex `w' = comp w` has `w' n₀' = true`, `w' ≠ top`
  have hw' : vertexComplement w n₀' = true := by simp [vertexComplement, hw]
  have hwt' : vertexComplement w ≠ top4V := fun h ↦ hwb (by
    rw [← vc_invol_r w, h]; decide)
  have hX := clearedGradX_eq_zero_of_N1 hMAR hcR hΔR hregR hn₀' hother' (vertexComplement w) hw'
    hwt'
  have hval (t : K) (hsr : IsSplitRegular (complementPoly P) ![t, x₃, x₂, x₁]) :
      eval (update W top4V t) (pderiv w P) = 0 := by
    have h := (clearedGradX_eq_zero_iff_eval_split hregR (vertexComplement w)).mp hX _ hsr
    have hren : pderiv (vertexComplement w) (complementPoly P) =
        rename vertexComplement (pderiv w P) := by
      rw [complementPoly]; exact pderiv_rename vc_inj_r w P
    rw [hren, eval_rename] at h
    have hfun : update W top4V t = splitProfX (complementPoly P) ![t, x₃, x₂, x₁] ∘
        vertexComplement := funext fun v ↦ (splitProfX_rev_r P t x₀ x₁ x₂ x₃ (hx0' t) v).symm
    rw [hfun]; exact h
  have hlin (t : K) : eval (update W top4V t) (pderiv w P) =
      t * layeredGradA P x₀ x₁ x₂ x₃ w + layeredGradB P x₀ x₁ x₂ x₃ w := by
    rw [eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt _ _ _).trans (hMA top4V)), hupd0,
      pderiv_comm_bt]
    rfl
  have h1 := hval t₁ hsr₁
  have h2 := hval t₂ hsr₂
  rw [hlin] at h1 h2
  have h3 : (t₁ - t₂) * layeredGradA P x₀ x₁ x₂ x₃ w = 0 := by linear_combination h1 - h2
  exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr ht)

end R2Rev

end IntegrableSystems.BHCC.GlobalO1Branch2W2
