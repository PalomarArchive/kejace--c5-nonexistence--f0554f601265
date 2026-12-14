module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2SubcaseIKill

/-!
# Leaf `(β)` `H₂` Class `(A-nc)` Subcase-II Narrowing

Builds on `LeafBetaH2SubcaseIKill` (`GapLeafBetaClassAncSubcaseII K`) over any infinite field `K`
of arbitrary characteristic, establishing:

1. **Exact `H₂₃ → T₀ → D` algebraic collapse and 5-variable multiaffine factorization**
   (`classAnc_subcaseII_h23_to_t0`, `classAnc_subcaseII_five_var_factor`,
   `classAnc_subcaseII_t0_dead4`):
   - `rename tripleCollapse MA = Q₂ * Q₃ * CA` and `rename tripleCollapse MB = Q₂ * Q₃ * CB`,
   - `rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0` (from `diagAlive_y0`),
   - whenever `MA ≠ 0`, `MA = g * mA`, `MB = g * mB`, `CA = g' * rename tripleCollapse mA`,
     `CB = g' * rename tripleCollapse mB` with `(mA, mB)` coprime, multiaffine in ALL variables
     (including `w1Sub 2`), `mA.vars ∪ mB.vars ⊆ {u₀, u₂, w₀₁, w₀₂, w₀₃}` (10 of 15 variables
     eliminated), `rename s1Collapse4 g' = 0` (`g'|_{S₁} = 0`), and `rename diagCollapse g' ≠ 0`,
   - unconditionally (whether `MA = 0` or `MA ≠ 0`), `{b, w₁₂, w₁₃, w₂₃}` are dead in `(CA, CB)`.
2. **`S₁^{(1)}` and `S₁^{(2)}` factorizations** (`exists_s1dir1_factor_of_classAnc`,
   `exists_s1dir2_factor_of_classAnc`) extracted directly from kernel-checked
   `phi2_lower0_solve_of_classAnc` and `phi3_lower0_solve_of_classAnc`: both carry the exact same
   nonconstant Möbius solve `μ(W^{(i)})`.
3. **Placement `φ₄` → `S₁^{(3)}` transfer** (`phi4_lowerA0_ne_zero_of_classAnc`,
   `phi4_lower0_solve_of_classAnc`, `exists_s1dir3_factor_of_classAnc`) using only already
   kernel-checked `h12Alive_y0`, `h12Alive_y1`, `h12Alive_y3`, `s1_lambda12_clearTwoSlots_of_classAnc`,
   and `clearedUpperW0_ne_zero_of_classAnc`: all four `S₁^{(i)}` (`i = 0, 1, 2, 3`) carry the exact
   same Möbius solve `μ(W^{(i)})` without applying `revDirPoly` to `P`.
4. **Strictly narrower `GapLeafBetaClassAncSubcaseIINarrow K`** and
   `gapLeafBetaClassAncSubcaseII_of_narrow`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section LeafBetaH2SubcaseIINarrow

variable {K : Type*} [Field K]

/-! ## 1. Exact `H₂₃ → T₀ → D` collapse and 5-variable multiaffine factorization -/

/-- Involution on `NonTop4` swapping `w1Sub 1` and `w1Sub 2`. -/
def _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapU1U2Fun (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 then w1Sub 2
  else if v = w1Sub 2 then w1Sub 1
  else v

def swapU1U2Equiv : NonTop4 ≃ NonTop4 where
  toFun := _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapU1U2Fun
  invFun := _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapU1U2Fun
  left_inv := by decide
  right_inv := by decide

/-- Involution on `NonTop4` swapping `w2Sub 1 2` and `w2Sub 0 2`. -/
def _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapW12W02Fun (v : NonTop4) : NonTop4 :=
  if v = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide)
  else if v = w2Sub 0 2 (by decide) then w2Sub 1 2 (by decide)
  else v

def swapW12W02Equiv : NonTop4 ≃ NonTop4 where
  toFun := _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapW12W02Fun
  invFun := _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapW12W02Fun
  left_inv := by decide
  right_inv := by decide

/-- Involution on `NonTop4` swapping `w2Sub 1 2` and `w2Sub 0 1`. -/
def _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapW12W01Fun (v : NonTop4) : NonTop4 :=
  if v = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide)
  else if v = w2Sub 0 1 (by decide) then w2Sub 1 2 (by decide)
  else v

def swapW12W01Equiv : NonTop4 ≃ NonTop4 where
  toFun := _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapW12W01Fun
  invFun := _p_GlobalO1LevelInf_LeafBetaH2SubcaseIINarrow_swapW12W01Fun
  left_inv := by decide
  right_inv := by decide

/-- Involution on `NonTop4` swapping `w1Sub 1` and `w1Sub 0`. -/
private def swapU1U0Fun (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 then w1Sub 0
  else if v = w1Sub 0 then w1Sub 1
  else v

private def swapU1U0Equiv : NonTop4 ≃ NonTop4 where
  toFun := swapU1U0Fun
  invFun := swapU1U0Fun
  left_inv := by decide
  right_inv := by decide

/-- The five surviving variables `{u₀, u₂, w₀₁, w₀₂, w₀₃}` of `(mA, mB)` on `Λ₂₃'`. -/
def fiveSurvivingVars : Finset NonTop4 :=
  {w1Sub 0, w1Sub 2, w2Sub 0 1 (by decide), w2Sub 0 2 (by decide), w2Sub 0 3 (by decide)}

/-- Collapse onto `S₁^{(1)} = {u₀ = u₂ = u₃, w₀₂ = w₀₃ = w₂₃}`. -/
def s1Collapse1 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 2 ∨ v = w1Sub 3 then w1Sub 0
  else if v = w2Sub 0 3 (by decide) ∨ v = w2Sub 2 3 (by decide) then w2Sub 0 2 (by decide)
  else v

/-- Collapse onto `S₁^{(2)} = {u₀ = u₁ = u₃, w₀₁ = w₀₃ = w₁₃}`. -/
def s1Collapse2 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 ∨ v = w1Sub 3 then w1Sub 0
  else if v = w2Sub 0 3 (by decide) ∨ v = w2Sub 1 3 (by decide) then w2Sub 0 1 (by decide)
  else v

/-- Collapse onto `S₁^{(3)} = {u₀ = u₁ = u₂, w₀₁ = w₀₂ = w₁₂}`. -/
def s1Collapse3 (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 ∨ v = w1Sub 2 then w1Sub 0
  else if v = w2Sub 0 2 (by decide) ∨ v = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide)
  else v

private theorem rename_clearOneSlot' {τ₁ τ₂ : Type*} [DecidableEq τ₁] [DecidableEq τ₂]
    (proj : τ₁ → τ₂) (incl : NonTop4 → τ₁) (σ : NonTop4)
    (αg βg : MvPolynomial τ₁ K) (R : MvPolynomial NonTop4 K) :
    rename proj (clearOneSlot incl σ αg βg R) =
      clearOneSlot (proj ∘ incl) σ (rename proj αg) (rename proj βg) R := by
  unfold clearOneSlot
  simp only [map_sub, map_mul, rename_rename]

private theorem rename_pderiv_comm' (coll : NonTop4 → NonTop4)
    {v : NonTop4} (hcv : ∀ y : NonTop4, coll y = v ↔ y = v) (f : MvPolynomial NonTop4 K) :
    rename coll (pderiv v f) = pderiv v (rename coll f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p w hp =>
    simp only [Derivation.leibniz, map_add, map_mul, rename_X, smul_eq_mul, hp, pderiv_X]
    by_cases hw : w = v
    · subst hw
      have hcw : coll w = w := (hcv w).mpr rfl
      simp only [hcw, Pi.single_eq_same, map_one]
    · have hne : coll w ≠ v := fun heq ↦ hw ((hcv w).mp heq)
      simp only [Pi.single_eq_of_ne hw, Pi.single_eq_of_ne hne, map_zero]

private theorem linear_factor_ne_zero {αg βg : MvPolynomial NonTop4 K} {σ : NonTop4}
    (hα : αg ≠ 0) (hσ_α : σ ∉ αg.vars) (hσ_β : σ ∉ βg.vars) :
    αg * X σ + βg ≠ 0 := by
  intro h0
  have hpd := congrArg (pderiv σ) h0
  rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
    pderiv_eq_zero_of_notMem_vars hσ_α, pderiv_eq_zero_of_notMem_vars hσ_β] at hpd
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
  exact hα hpd

private theorem clearOneSlot_mul_right_notMem' [Infinite K]
    (σ : NonTop4) (α₀ β₀ hS α : MvPolynomial NonTop4 K) (hσ : σ ∉ α.vars) :
    clearOneSlot id σ α₀ β₀ (hS * α) = clearOneSlot id σ α₀ β₀ hS * α := by
  have hae : aeval (fun w ↦ if w = σ then (0 : MvPolynomial NonTop4 K) else X w) α = α := by
    have h1 : aeval (X : NonTop4 → MvPolynomial NonTop4 K) α = α := by simp
    conv_rhs => rw [← h1]
    refine aeval_eq_of_eq_on_vars fun w hw ↦ ?_
    have hne : w ≠ σ := fun heq ↦ hσ (heq ▸ hw)
    simp [hne]
  unfold clearOneSlot
  simp only [rename_id, AlgHom.id_apply, map_mul, hae, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars hσ, smul_eq_mul, mul_zero, zero_add]
  ring

private theorem clearOneSlot_eq_zero_of_linear_dvd [Infinite K]
    {σ : NonTop4} {α₀ β₀ hS : MvPolynomial NonTop4 K}
    (hα₀ : α₀ ≠ 0) (hσ_α : σ ∉ α₀.vars) (hσ_β : σ ∉ β₀.vars)
    (hdeg : hS.degreeOf σ ≤ 1) (hdvd : (α₀ * X σ + β₀) ∣ hS) :
    clearOneSlot id σ α₀ β₀ hS = 0 := by
  obtain ⟨q, rfl⟩ := hdvd
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα₀ fun g hg ↦ ?_
  rw [eval_clearOneSlot id σ α₀ β₀ hdeg g hg, Function.comp_id, map_mul, map_add, map_mul,
    eval_X, update_self, eval_update_of_notMem_vars hσ_α, eval_update_of_notMem_vars hσ_β]
  have h0 : eval g α₀ * (-eval g β₀ / eval g α₀) + eval g β₀ = 0 := by
    field_simp [hg]; ring
  rw [h0, zero_mul, mul_zero]

private theorem rename_eq_self_of_eq_on_vars {σ : Type*} {f : σ → σ}
    {p : MvPolynomial σ K} (h : ∀ v ∈ p.vars, f v = v) :
    rename f p = p := by
  have h1 : rename f p = rename id p := rename_eq_of_eq_on_vars h
  rwa [rename_id, AlgHom.id_apply] at h1

private theorem dvd_left_of_coprime_mul {d g cA cB : MvPolynomial NonTop4 K}
    (hcop : ∀ q, q ∣ cA → q ∣ cB → IsUnit q) (hdA : d ∣ g * cA) (hdB : d ∣ g * cB) :
    d ∣ g := by
  classical
  letI : GCDMonoid (MvPolynomial NonTop4 K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial NonTop4 K)
  by_cases hg : g = 0
  · simp [hg]
  · obtain ⟨kA, hkA⟩ := hdA
    obtain ⟨kB, hkB⟩ := hdB
    have hd : d ≠ 0 := by
      intro h0; subst h0; simp only [zero_mul] at hkA hkB
      have hA0 : cA = 0 := (mul_eq_zero.mp hkA).resolve_left hg
      have hB0 : cB = 0 := (mul_eq_zero.mp hkB).resolve_left hg
      exact not_isUnit_zero (hcop 0 (by simp [hA0]) (by simp [hB0]))
    set q := gcd d g
    obtain ⟨d', hd'⟩ := gcd_dvd_left d g
    obtain ⟨g', hg'⟩ := gcd_dvd_right d g
    have hq_ne : q ≠ 0 := fun h0 ↦ hd (by rw [hd']; change q * d' = 0; rw [h0, zero_mul])
    have hd'g' : IsRelPrime d' g' := by
      intro r hrd hrg
      have hrq : q * r ∣ gcd d g :=
        dvd_gcd (hd' ▸ mul_dvd_mul_left q hrd) (hg' ▸ mul_dvd_mul_left q hrg)
      obtain ⟨s, hs⟩ := hrq
      have h1 : q * (r * s) = q * 1 := by rw [← mul_assoc, ← hs, mul_one]
      exact isUnit_iff_exists_inv.mpr ⟨s, mul_left_cancel₀ hq_ne h1⟩
    have hd'_dvd_cA : d' ∣ cA := by
      refine hd'g'.dvd_of_dvd_mul_left ⟨kA, ?_⟩
      refine mul_left_cancel₀ hq_ne ?_
      calc q * (g' * cA) = g * cA := by rw [← mul_assoc, ← hg']
        _ = d * kA := hkA
        _ = q * (d' * kA) := by rw [hd', mul_assoc]
    have hd'_dvd_cB : d' ∣ cB := by
      refine hd'g'.dvd_of_dvd_mul_left ⟨kB, ?_⟩
      refine mul_left_cancel₀ hq_ne ?_
      calc q * (g' * cB) = g * cB := by rw [← mul_assoc, ← hg']
        _ = d * kB := hkB
        _ = q * (d' * kB) := by rw [hd', mul_assoc]
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hcop d' hd'_dvd_cA hd'_dvd_cB)
    exact ⟨u * g', by
      calc g = q * g' := hg'
        _ = (q * (d' * u)) * g' := by rw [hu, mul_one]
        _ = d * (u * g') := by rw [hd']; ring⟩

/-- **Exact `H₂₃ → T₀` transfer and diagonal nonvanishing of `(CA, CB)`:**
`rename tripleCollapse (MA, MB) = Q₂ * Q₃ * (CA, CB)` and `rename diagCollapse (CA, CB) ≠ (0, 0)`. -/
theorem classAnc_subcaseII_h23_to_t0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α β CA CB MA MB : MvPolynomial NonTop4 K} (hα : α ≠ 0)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hCA_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topASub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCB_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topBSub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (hMA_eq : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA)
    (hMB_eq : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB) :
    rename tripleCollapse MA =
      (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA ∧
    rename tripleCollapse MB =
      (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
      (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB ∧
    (rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0) := by
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  set α₂₃ := rename shiftS1ToH23 α
  set β₂₃ := rename shiftS1ToH23 β
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have ht_α : rename tripleCollapse α₂₃ = α₀ := by
    rw [rename_rename]
    refine rename_eq_of_eq_on_vars fun v hv ↦ ?_
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have ht_β : rename tripleCollapse β₂₃ = β₀ := by
    rw [rename_rename]
    refine rename_eq_of_eq_on_vars fun v hv ↦ ?_
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  have hQ1_ne : α₀ * X (w3Sub 1) + β₀ ≠ 0 :=
    linear_factor_ne_zero hα₀_ne (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hproj (R M_R C_R : MvPolynomial NonTop4 K)
      (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R)
      (hMeq : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R =
        (α₂₃ * X (w3Sub 1) + β₂₃) * M_R) :
      rename tripleCollapse M_R =
        (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R := by
    have h1 := congrArg (rename tripleCollapse) hMeq
    rw [rename_clearOneSlot', (funext (by decide) : tripleCollapse ∘ pairCollapse23 = tripleCollapse),
      map_mul, map_add, map_mul, rename_X, (by decide : tripleCollapse (w3Sub 1) = w3Sub 1),
      ht_α, ht_β] at h1
    have hcomp := clearOneSlot_comp_coll tripleCollapse id (w3Sub 0) (by decide) α₀ β₀ R
    rw [Function.id_comp] at hcomp
    rw [hcomp, hCeq] at h1
    refine mul_left_cancel₀ hQ1_ne ?_
    linear_combination -h1
  refine ⟨hproj _ MA CA hCA_eq hMA_eq, hproj _ MB CB hCB_eq hMB_eq, ?_⟩
  -- Diagonal nonvanishing `(CA|_D, CB|_D) ≠ (0, 0)` from `diagAlive_y0 h`
  by_contra hD0
  have hCAD : rename diagCollapse CA = 0 := not_not.mp (not_or.mp hD0).1
  have hCBD : rename diagCollapse CB = 0 := not_not.mp (not_or.mp hD0).2
  set αD := rename diagCollapse α₀
  set βD := rename diagCollapse β₀
  have hαD_eq : αD = rename swapU1U0Equiv α₀ :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hv)
      subst hv1; decide
  have hαD_ne : αD ≠ 0 := by
    rw [hαD_eq]
    exact (map_ne_zero_iff _ (rename_injective _ swapU1U0Equiv.injective)).mpr hα₀_ne
  have hclD (R C_R : MvPolynomial NonTop4 K)
      (hCeq : clearOneSlot id (w3Sub 0) α₀ β₀ (rename tripleCollapse R) =
        (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * C_R)
      (hCD : rename diagCollapse C_R = 0) :
      clearOneSlot id (w3Sub 0) αD βD (rename diagCollapse R) = 0 := by
    have h1 := congrArg (rename diagCollapse) hCeq
    rw [rename_clearOneSlot', Function.comp_id, map_mul, hCD, mul_zero] at h1
    have hcomp := clearOneSlot_comp_coll diagCollapse id (w3Sub 0) (by decide) αD βD
      (rename tripleCollapse R)
    rw [Function.id_comp, rename_rename, diagCollapse_tripleCollapse] at hcomp
    rwa [hcomp] at h1
  have hclA := hclD (topASub P) CA hCA_eq hCAD
  have hclB := hclD (topBSub P) CB hCB_eq hCBD
  have hMA_P := h.multiAffine
  have hAD_deg : (rename diagCollapse (topASub P)).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage diagCollapse (topASub P) (w3Sub 0) (by decide)
    have hfix : diagCollapse (w3Sub 0) = w3Sub 0 := by decide
    rw [hfix] at h1
    exact h1.trans (degreeOf_restrictNonTop_le
      (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) _)
  have hBD_deg : (rename diagCollapse (topBSub P)).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage diagCollapse (topBSub P) (w3Sub 0) (by decide)
    have hfix : diagCollapse (w3Sub 0) = w3Sub 0 := by decide
    rw [hfix] at h1
    exact h1.trans (degreeOf_restrictNonTop_le hMA_P _)
  have hWD0 : rename diagCollapse (wronskianSub P (w3Sub 0)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hαD_ne fun g hg ↦ ?_
    set t : K := -eval g βD / eval g αD
    have hevA := congrArg (MvPolynomial.eval g) hclA
    rw [map_zero, eval_clearOneSlot id (w3Sub 0) αD βD hAD_deg g hg, Function.comp_id] at hevA
    have hAt : eval (update g (w3Sub 0) t) (rename diagCollapse (topASub P)) = 0 :=
      (mul_eq_zero.mp hevA).resolve_left hg
    have hevB := congrArg (MvPolynomial.eval g) hclB
    rw [map_zero, eval_clearOneSlot id (w3Sub 0) αD βD hBD_deg g hg, Function.comp_id] at hevB
    have hBt : eval (update g (w3Sub 0) t) (rename diagCollapse (topBSub P)) = 0 :=
      (mul_eq_zero.mp hevB).resolve_left hg
    have hA1 := eval_update_of_degreeOf_le_one hAD_deg g t
    have hB1 := eval_update_of_degreeOf_le_one hBD_deg g t
    have hAf := eval_update_of_degreeOf_le_one hAD_deg g (g (w3Sub 0))
    have hBf := eval_update_of_degreeOf_le_one hBD_deg g (g (w3Sub 0))
    rw [hAt] at hA1; rw [hBt] at hB1
    rw [update_eq_self] at hAf hBf
    have hA_sub : eval g (rename diagCollapse (topASub P)) =
        (g (w3Sub 0) - t) * eval g (pderiv (w3Sub 0) (rename diagCollapse (topASub P))) := by
      linear_combination hAf - hA1
    have hB_sub : eval g (rename diagCollapse (topBSub P)) =
        (g (w3Sub 0) - t) * eval g (pderiv (w3Sub 0) (rename diagCollapse (topBSub P))) := by
      linear_combination hBf - hB1
    rw [wronskianSub, map_sub, map_mul, map_mul,
      rename_pderiv_comm' diagCollapse (by decide), rename_pderiv_comm' diagCollapse (by decide),
      map_sub, map_mul, map_mul, hA_sub, hB_sub]
    ring
  exact diagAlive_y0 h hWD0

/-- **5-variable multiaffine factorization on `Λ₂₃'` and `T₀` in Subcase II:**
Whenever `MA ≠ 0`, `(MA, MB) = g * (mA, mB)` and `(CA, CB) = g' * rename tripleCollapse (mA, mB)`
where `(mA, mB)` is coprime, multiaffine in ALL variables (including `w1Sub 2`), supported only in
`fiveSurvivingVars = {u₀, u₂, w₀₁, w₀₂, w₀₃}`, with `rename s1Collapse4 g' = 0` and
`rename diagCollapse g' ≠ 0`. -/
theorem classAnc_subcaseII_five_var_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β CA CB MA MB : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hQ0_dvd : (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS)
    (hΛ23A : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0)
    (hΛ23B : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0)
    (hCAB_ne : CA ≠ 0 ∨ CB ≠ 0)
    (hCA_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topASub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCB_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topBSub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (hMA_eq : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA)
    (hMB_eq : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB)
    (hMA_ne : MA ≠ 0)
    (hdead5 : ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4),
      pderiv v MA * MB - MA * pderiv v MB = 0) :
    ∃ g g' mA mB : MvPolynomial NonTop4 K,
      g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0 := by
  have hα_subA : α.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have hβ_subA : β.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  set α₂₃ := rename shiftS1ToH23 α
  set β₂₃ := rename shiftS1ToH23 β
  have hα₀_ne : α₀ ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW; decide
  have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW; decide
  have hα₂₃_ne : α₂₃ ≠ 0 := by
    rw [hα₂₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
  have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hα₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hβ₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hQ1_ne : α₀ * X (w3Sub 1) + β₀ ≠ 0 :=
    linear_factor_ne_zero hα₀_ne (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hQ2_ne : α₀ * X (w3Sub 2) + β₀ ≠ 0 :=
    linear_factor_ne_zero hα₀_ne (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hQ3_ne : α₀ * X (w3Sub 3) + β₀ ≠ 0 :=
    linear_factor_ne_zero hα₀_ne (fun hv ↦ absurd (hα₀_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₀_sub hv) (by decide))
  have hQ23_ne : α₂₃ * X (w3Sub 1) + β₂₃ ≠ 0 :=
    linear_factor_ne_zero hα₂₃_ne (fun hv ↦ absurd (hα₂₃_sub hv) (by decide))
      (fun hv ↦ absurd (hβ₂₃_sub hv) (by decide))
  -- Recover canonical variable & degree bounds on `(CA, CB)` and `(MA, MB)` by uniqueness
  obtain ⟨_, _, _, _, CA', CB', _, hC_noY, hCA'_u1, hCB'_u1, hCA'_eq, hCB'_eq⟩ :=
    classAnc_mobius_and_t0_factor h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc
  have hQ123_ne : (α₀ * X (w3Sub 1) + β₀) * (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQ1_ne hQ2_ne) hQ3_ne
  have hCA_uniq : CA' = CA := mul_left_cancel₀ hQ123_ne (hCA'_eq.symm.trans hCA_eq)
  have hCB_uniq : CB' = CB := mul_left_cancel₀ hQ123_ne (hCB'_eq.symm.trans hCB_eq)
  rw [hCA_uniq] at hC_noY hCA'_u1
  rw [hCB_uniq] at hC_noY hCB'_u1
  obtain ⟨MA', MB', _, hy0_MA, hy0_MB, hy1_MA, hy1_MB, hu3_MA, hu3_MB, hM_deg, hMA'_eq, hMB'_eq⟩ :=
    classAnc_h23_lambdaPrime_factor h hα hcop hα_subW hβ_subW hΛ23A hΛ23B
  have hMA_uniq : MA' = MA := mul_left_cancel₀ hQ23_ne (hMA'_eq.symm.trans hMA_eq)
  have hMB_uniq : MB' = MB := mul_left_cancel₀ hQ23_ne (hMB'_eq.symm.trans hMB_eq)
  rw [hMA_uniq] at hy0_MA hy1_MA hu3_MA hM_deg
  rw [hMB_uniq] at hy0_MB hy1_MB hu3_MB hM_deg
  -- `H₂₃ → T₀` transfer & diagonal nonvanishing
  obtain ⟨hMA_t0, hMB_t0, hCD_ne⟩ :=
    classAnc_subcaseII_h23_to_t0 h hα hα_subW hβ_subW hCA_eq hCB_eq hMA_eq hMB_eq
  -- Coprime factorization `MA = g * mA`, `MB = g * mB`
  obtain ⟨g, mA, mB, hg_ne, hmA_ne, hMA_fac, hMB_fac, hm_cop⟩ :=
    exists_coprime_factor MA MB hMA_ne
  -- Eliminate `{b, u₁, w₁₂, w₁₃, w₂₃}` from `(mA, mB)` using `hdead5`
  have hm_deg_off (v : NonTop4) (hv : v ≠ w1Sub 2) : mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1 := by
    refine ⟨(degreeOf_dvd_le hMA_ne ⟨g, by rw [hMA_fac, mul_comm]⟩ v).trans (hM_deg v hv).1, ?_⟩
    by_cases hMB0 : MB = 0
    · have hmB0 : mB = 0 := (mul_eq_zero.mp (hMB_fac.symm.trans hMB0)).resolve_left hg_ne
      rw [hmB0, degreeOf_zero]; exact Nat.zero_le 1
    · exact (degreeOf_dvd_le hMB0 ⟨g, by rw [hMB_fac, mul_comm]⟩ v).trans (hM_deg v hv).2
  have hnot5 (v : NonTop4) (hv : v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4)) : v ∉ mA.vars ∧ v ∉ mB.vars := by
    have hv_ne : v ≠ w1Sub 2 :=
      (by decide : ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4), v ≠ w1Sub 2) v hv
    have hw0 : mA * pderiv v mB = mB * pderiv v mA := by
      have h1 := hdead5 v hv
      rw [hMA_fac, hMB_fac, Derivation.leibniz, Derivation.leibniz] at h1
      have h2 : g ^ 2 * (pderiv v mA * mB - mA * pderiv v mB) = 0 := by
        simp only [smul_eq_mul] at h1; linear_combination h1
      have h3 : pderiv v mA * mB - mA * pderiv v mB = 0 :=
        (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hg_ne)
      linear_combination -h3
    exact notMem_vars_of_coprime_wron_zero hmA_ne hm_cop (hm_deg_off v hv_ne).1
      (hm_deg_off v hv_ne).2 hw0
  -- Eliminate `{y₀, y₁, u₃}` from `(mA, mB)` via `notMem_vars_of_dvd`
  have hnot_m (v : NonTop4) (hA : v ∉ MA.vars) (hB : v ∉ MB.vars) :
      v ∉ mA.vars ∧ v ∉ mB.vars := by
    refine ⟨notMem_vars_of_dvd hMA_ne ⟨g, by rw [hMA_fac, mul_comm]⟩ hA, ?_⟩
    by_cases hMB0 : MB = 0
    · have hmB0 : mB = 0 := (mul_eq_zero.mp (hMB_fac.symm.trans hMB0)).resolve_left hg_ne
      rw [hmB0, vars_0]; exact Finset.notMem_empty _
    · exact notMem_vars_of_dvd hMB0 ⟨g, by rw [hMB_fac, mul_comm]⟩ hB
  have hnot_y0 := hnot_m (w3Sub 0) hy0_MA hy0_MB
  have hnot_y1 := hnot_m (w3Sub 1) hy1_MA hy1_MB
  have hnot_u3 := hnot_m (w1Sub 3) hu3_MA hu3_MB
  have hnot_u1 := hnot5 (w1Sub 1) (by decide)
  -- Since `u₁, u₃ ∉ vars(mA, mB)`, `tripleCollapse` agrees with `swapU1U2Equiv` on `(mA, mB)`!
  have htr_eq_swap (F : MvPolynomial NonTop4 K) (hu1 : w1Sub 1 ∉ F.vars) (hu3 : w1Sub 3 ∉ F.vars) :
      rename tripleCollapse F = rename swapU1U2Equiv F :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have h1 : v ≠ w1Sub 1 := fun heq ↦ hu1 (heq ▸ hv)
      have h3 : v ≠ w1Sub 3 := fun heq ↦ hu3 (heq ▸ hv)
      exact (by decide : ∀ v : NonTop4, v ≠ w1Sub 1 → v ≠ w1Sub 3 →
        tripleCollapse v = swapU1U2Equiv v) v h1 h3
  have htr_mA : rename tripleCollapse mA = rename swapU1U2Equiv mA :=
    htr_eq_swap mA hnot_u1.1 hnot_u3.1
  have htr_mB : rename tripleCollapse mB = rename swapU1U2Equiv mB :=
    htr_eq_swap mB hnot_u1.2 hnot_u3.2
  have hcA_ne : rename tripleCollapse mA ≠ 0 := by
    rw [htr_mA]; exact (map_ne_zero_iff _ (rename_injective _ swapU1U2Equiv.injective)).mpr hmA_ne
  have hc_cop : ∀ q, q ∣ rename tripleCollapse mA → q ∣ rename tripleCollapse mB → IsUnit q := by
    rw [htr_mA, htr_mB]; exact coprime_rename_of_equiv swapU1U2Equiv hm_cop
  -- Cancel `Q₂ * Q₃` from `rename tripleCollapse g`
  have hgT_A : rename tripleCollapse g * rename tripleCollapse mA =
      (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * CA := by
    rw [← map_mul, ← hMA_fac, hMA_t0]
  have hgT_B : rename tripleCollapse g * rename tripleCollapse mB =
      (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) * CB := by
    rw [← map_mul, ← hMB_fac, hMB_t0]
  have hQ23_dvd_gT : (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) ∣
      rename tripleCollapse g :=
    dvd_left_of_coprime_mul hc_cop ⟨CA, hgT_A⟩ ⟨CB, hgT_B⟩
  obtain ⟨g', hg'_eq⟩ := hQ23_dvd_gT
  have hQ2Q3_ne : (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) ≠ 0 :=
    mul_ne_zero hQ2_ne hQ3_ne
  have hCA_fac : CA = g' * rename tripleCollapse mA := by
    refine mul_left_cancel₀ hQ2Q3_ne ?_
    rw [← hgT_A, hg'_eq]; ring
  have hCB_fac : CB = g' * rename tripleCollapse mB := by
    refine mul_left_cancel₀ hQ2Q3_ne ?_
    rw [← hgT_B, hg'_eq]; ring
  have hg'_ne : g' ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hCA_fac hCB_fac
    exact hCAB_ne.elim (fun hA ↦ hA hCA_fac) (fun hB ↦ hB hCB_fac)
  have hCA_ne : CA ≠ 0 := hCA_fac ▸ mul_ne_zero hg'_ne hcA_ne
  -- Eliminate `y₂, y₃` from `(mA, mB)` using `y₂, y₃ ∉ CA.vars, CB.vars`
  have hnot_y23 (v : NonTop4) (hv : v = w3Sub 2 ∨ v = w3Sub 3) : v ∉ mA.vars ∧ v ∉ mB.vars := by
    have hv_in : v ∈ ({w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3} : Finset NonTop4) := by
      rcases hv with rfl | rfl <;> decide
    have hv_fix : swapU1U2Equiv v = v := by rcases hv with rfl | rfl <;> decide
    have hc_not_A : v ∉ (rename tripleCollapse mA).vars :=
      notMem_vars_of_dvd hCA_ne ⟨g', by rw [hCA_fac, mul_comm]⟩ (hC_noY v hv_in).1
    rw [htr_mA] at hc_not_A
    have hmA_not : v ∉ mA.vars := fun hmem ↦
      hc_not_A (hv_fix ▸ (mem_vars_rename_of_injective swapU1U2Equiv.injective mA v).mpr hmem)
    refine ⟨hmA_not, ?_⟩
    by_cases hCB0 : CB = 0
    · have hcB0 : rename tripleCollapse mB = 0 :=
        (mul_eq_zero.mp (hCB_fac.symm.trans hCB0)).resolve_left hg'_ne
      rw [htr_mB] at hcB0
      have hmB0 : mB = 0 := (map_eq_zero_iff _ (rename_injective _ swapU1U2Equiv.injective)).mp hcB0
      rw [hmB0, vars_0]; exact Finset.notMem_empty _
    · have hc_not_B : v ∉ (rename tripleCollapse mB).vars :=
        notMem_vars_of_dvd hCB0 ⟨g', by rw [hCB_fac, mul_comm]⟩ (hC_noY v hv_in).2
      rw [htr_mB] at hc_not_B
      exact fun hmem ↦
        hc_not_B (hv_fix ▸ (mem_vars_rename_of_injective swapU1U2Equiv.injective mB v).mpr hmem)
  have hnot_y2 := hnot_y23 (w3Sub 2) (Or.inl rfl)
  have hnot_y3 := hnot_y23 (w3Sub 3) (Or.inr rfl)
  have hnot_b := hnot5 bSub (by decide)
  have hnot_w12 := hnot5 (w2Sub 1 2 (by decide)) (by decide)
  have hnot_w13 := hnot5 (w2Sub 1 3 (by decide)) (by decide)
  have hnot_w23 := hnot5 (w2Sub 2 3 (by decide)) (by decide)
  have hvars_sub (F : MvPolynomial NonTop4 K)
      (hb : bSub ∉ F.vars) (hu1 : w1Sub 1 ∉ F.vars) (hu3 : w1Sub 3 ∉ F.vars)
      (hw12 : w2Sub 1 2 (by decide) ∉ F.vars) (hw13 : w2Sub 1 3 (by decide) ∉ F.vars)
      (hw23 : w2Sub 2 3 (by decide) ∉ F.vars) (hy0 : w3Sub 0 ∉ F.vars) (hy1 : w3Sub 1 ∉ F.vars)
      (hy2 : w3Sub 2 ∉ F.vars) (hy3 : w3Sub 3 ∉ F.vars) : F.vars ⊆ fiveSurvivingVars := by
    intro v hv
    have hne : v ≠ bSub ∧ v ≠ w1Sub 1 ∧ v ≠ w1Sub 3 ∧ v ≠ w2Sub 1 2 (by decide) ∧
        v ≠ w2Sub 1 3 (by decide) ∧ v ≠ w2Sub 2 3 (by decide) ∧ v ≠ w3Sub 0 ∧ v ≠ w3Sub 1 ∧
        v ≠ w3Sub 2 ∧ v ≠ w3Sub 3 :=
      ⟨fun e ↦ hb (e ▸ hv), fun e ↦ hu1 (e ▸ hv), fun e ↦ hu3 (e ▸ hv),
       fun e ↦ hw12 (e ▸ hv), fun e ↦ hw13 (e ▸ hv), fun e ↦ hw23 (e ▸ hv),
       fun e ↦ hy0 (e ▸ hv), fun e ↦ hy1 (e ▸ hv), fun e ↦ hy2 (e ▸ hv), fun e ↦ hy3 (e ▸ hv)⟩
    exact (by decide : ∀ v : NonTop4,
      v ≠ bSub ∧ v ≠ w1Sub 1 ∧ v ≠ w1Sub 3 ∧ v ≠ w2Sub 1 2 (by decide) ∧
      v ≠ w2Sub 1 3 (by decide) ∧ v ≠ w2Sub 2 3 (by decide) ∧ v ≠ w3Sub 0 ∧ v ≠ w3Sub 1 ∧
      v ≠ w3Sub 2 ∧ v ≠ w3Sub 3 → v ∈ fiveSurvivingVars) v hne
  have hmA_sub : mA.vars ⊆ fiveSurvivingVars :=
    hvars_sub mA hnot_b.1 hnot_u1.1 hnot_u3.1 hnot_w12.1 hnot_w13.1 hnot_w23.1
      hnot_y0.1 hnot_y1.1 hnot_y2.1 hnot_y3.1
  have hmB_sub : mB.vars ⊆ fiveSurvivingVars :=
    hvars_sub mB hnot_b.2 hnot_u1.2 hnot_u3.2 hnot_w12.2 hnot_w13.2 hnot_w23.2
      hnot_y0.2 hnot_y1.2 hnot_y2.2 hnot_y3.2
  -- Multiaffinity in ALL variables, including `w1Sub 2` (from `CA.degreeOf (w1Sub 1) ≤ 1`)
  have hm_deg_all (v : NonTop4) : mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1 := by
    by_cases hv : v = w1Sub 2
    · subst hv
      have hsw_deg (F : MvPolynomial NonTop4 K) :
          F.degreeOf (w1Sub 2) ≤ (rename swapU1U2Equiv F).degreeOf (w1Sub 1) := by
        have h1 := degreeOf_rename_le_of_unique_preimage swapU1U2Equiv.symm
          (rename swapU1U2Equiv F) (w1Sub 1) (fun x hx ↦ swapU1U2Equiv.symm.injective hx)
        rw [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] at h1
        have h2 : swapU1U2Equiv.symm (w1Sub 1) = w1Sub 2 := by decide
        rwa [h2] at h1
      have hA2 : mA.degreeOf (w1Sub 2) ≤ 1 := by
        refine (hsw_deg mA).trans ?_
        rw [← htr_mA]
        exact (degreeOf_dvd_le hCA_ne ⟨g', by rw [hCA_fac, mul_comm]⟩ (w1Sub 1)).trans hCA'_u1
      have hB2 : mB.degreeOf (w1Sub 2) ≤ 1 := by
        by_cases hCB0 : CB = 0
        · have hcB0 : rename tripleCollapse mB = 0 :=
            (mul_eq_zero.mp (hCB_fac.symm.trans hCB0)).resolve_left hg'_ne
          rw [htr_mB] at hcB0
          have hmB0 : mB = 0 :=
            (map_eq_zero_iff _ (rename_injective _ swapU1U2Equiv.injective)).mp hcB0
          rw [hmB0, degreeOf_zero]; exact Nat.zero_le 1
        · refine (hsw_deg mB).trans ?_
          rw [← htr_mB]
          exact (degreeOf_dvd_le hCB0 ⟨g', by rw [hCB_fac, mul_comm]⟩ (w1Sub 1)).trans hCB'_u1
      exact ⟨hA2, hB2⟩
    · exact hm_deg_off v hv
  -- `rename s1Collapse4 g' = 0` from `Q₀ ∣ hS` (`H₀ = 0`) and `s1Collapse4` fixing `cA`
  have hg'_s1 : rename s1Collapse4 g' = 0 := by
    have hMA_P := h.multiAffine
    have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
    have hs1_deg : (rename s1Collapse4 (topASub P)).degreeOf (w3Sub 0) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) (w3Sub 0) (by decide)
      have hfix : s1Collapse4 (w3Sub 0) = w3Sub 0 := by decide
      rw [hfix] at h1
      exact h1.trans (degreeOf_restrictNonTop_le
        (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) _)
    have hhS_deg : hS.degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨α, hAeq⟩ (w3Sub 0)).trans hs1_deg
    have hH₀_zero : clearOneSlot id (w3Sub 0) α₀ β₀ hS = 0 :=
      clearOneSlot_eq_zero_of_linear_dvd hα₀_ne (fun hv ↦ absurd (hα₀_sub hv) (by decide))
        (fun hv ↦ absurd (hβ₀_sub hv) (by decide)) hhS_deg hQ0_dvd
    have hs1_α₀ : rename s1Collapse4 α₀ = α₀ :=
      rename_eq_self_of_eq_on_vars fun v hv ↦ by
        have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hα₀_sub hv)
        subst hv1; decide
    have hs1_β₀ : rename s1Collapse4 β₀ = β₀ :=
      rename_eq_self_of_eq_on_vars fun v hv ↦ by
        have hv1 : v = w1Sub 1 := Finset.mem_singleton.mp (hβ₀_sub hv)
        subst hv1; decide
    have h1 := congrArg (rename s1Collapse4) hCA_eq
    rw [rename_clearOneSlot', Function.comp_id, hs1_α₀, hs1_β₀] at h1
    have hcomp := clearOneSlot_comp_coll s1Collapse4 id (w3Sub 0) (by decide) α₀ β₀
      (rename tripleCollapse (topASub P))
    rw [Function.id_comp, rename_rename,
      (funext (by decide) : s1Collapse4 ∘ tripleCollapse = s1Collapse4), hAeq,
      clearOneSlot_mul_right_notMem' (w3Sub 0) α₀ β₀ hS α
        (fun hv ↦ absurd (hα_subW hv) (by decide)),
      hH₀_zero, zero_mul] at hcomp
    rw [hcomp] at h1
    simp only [map_mul, map_add, rename_X, hs1_α₀, hs1_β₀,
      (by decide : s1Collapse4 (w3Sub 1) = w3Sub 1),
      (by decide : s1Collapse4 (w3Sub 2) = w3Sub 2),
      (by decide : s1Collapse4 (w3Sub 3) = w3Sub 3)] at h1
    have hCAs1 : rename s1Collapse4 CA = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hQ123_ne
    rw [hCA_fac, map_mul] at hCAs1
    have hcA_fix : rename s1Collapse4 (rename tripleCollapse mA) = rename tripleCollapse mA := by
      refine rename_eq_self_of_eq_on_vars fun v hv ↦ ?_
      rw [htr_mA] at hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapU1U2Equiv mA hv)
      exact (by decide : ∀ u ∈ fiveSurvivingVars, s1Collapse4 (swapU1U2Equiv u) = swapU1U2Equiv u)
        u (hmA_sub hu)
    rw [hcA_fix] at hCAs1
    exact (mul_eq_zero.mp hCAs1).resolve_right hcA_ne
  -- `rename diagCollapse g' ≠ 0` from `(CA|_D, CB|_D) ≠ (0, 0)`
  have hg'_D : rename diagCollapse g' ≠ 0 := by
    intro h0
    rcases hCD_ne with hA | hB
    · apply hA; rw [hCA_fac, map_mul, h0, zero_mul]
    · apply hB; rw [hCB_fac, map_mul, h0, zero_mul]
  exact ⟨g, g', mA, mB, hg_ne, hg'_ne, hmA_ne, hMA_fac, hMB_fac, hCA_fac, hCB_fac, hm_cop,
    hmA_sub, hmB_sub, hm_deg_all, hg'_s1, hg'_D⟩

/-- **Unconditional deadness of `{b, w₁₂, w₁₃, w₂₃}` in `(CA, CB)` on `T₀`** (both `MA = 0` and
`MA ≠ 0`). -/
theorem classAnc_subcaseII_t0_dead4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β CA CB MA MB : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hQ0_dvd : (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS)
    (hΛ23A : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0)
    (hΛ23B : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0)
    (hCAB_ne : CA ≠ 0 ∨ CB ≠ 0)
    (hCA_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topASub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA)
    (hCB_eq : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
      (rename tripleCollapse (topBSub P)) =
        (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
        (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB)
    (hMA_eq : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA)
    (hMB_eq : clearOneSlot pairCollapse23 (w3Sub 0)
      (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
        (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB)
    (hdead5 : MA ≠ 0 → ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4),
      pderiv v MA * MB - MA * pderiv v MB = 0) :
    ∀ v ∈ ({bSub, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)} :
      Finset NonTop4), pderiv v CA * CB - CA * pderiv v CB = 0 := by
  intro v hv
  by_cases hMA0 : MA = 0
  · obtain ⟨hMA_t0, _, _⟩ :=
      classAnc_subcaseII_h23_to_t0 h hα hα_subW hβ_subW hCA_eq hCB_eq hMA_eq hMB_eq
    rw [hMA0, map_zero] at hMA_t0
    set α₀ := rename shiftS1GraphEquiv α
    set β₀ := rename shiftS1GraphEquiv β
    have hα₀_ne : α₀ ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
    have hα₀_sub : α₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hu)
      have hwW : w = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hw)
      subst hwW; decide
    have hβ₀_sub : β₀.vars ⊆ ({w1Sub 1} : Finset NonTop4) := by
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hu)
      have hwW : w = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hw)
      subst hwW; decide
    have hQ23_ne : (α₀ * X (w3Sub 2) + β₀) * (α₀ * X (w3Sub 3) + β₀) ≠ 0 :=
      mul_ne_zero
        (linear_factor_ne_zero hα₀_ne (fun h' ↦ absurd (hα₀_sub h') (by decide))
          (fun h' ↦ absurd (hβ₀_sub h') (by decide)))
        (linear_factor_ne_zero hα₀_ne (fun h' ↦ absurd (hα₀_sub h') (by decide))
          (fun h' ↦ absurd (hβ₀_sub h') (by decide)))
    have hCA0 : CA = 0 := (mul_eq_zero.mp hMA_t0.symm).resolve_left hQ23_ne
    rw [hCA0, map_zero, zero_mul, zero_mul, sub_zero]
  · obtain ⟨_, g', mA, mB, _, _, _, _, _, hCA_fac, hCB_fac, _, hmA_sub, hmB_sub, _, _, _⟩ :=
      classAnc_subcaseII_five_var_factor h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq hQ0_dvd
        hΛ23A hΛ23B hCAB_ne hCA_eq hCB_eq hMA_eq hMB_eq hMA0 (hdead5 hMA0)
    have hnot_tr (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ fiveSurvivingVars) :
        v ∉ (rename tripleCollapse F).vars := by
      intro hmem
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename tripleCollapse F hmem)
      exact (by decide : ∀ u ∈ fiveSurvivingVars,
        ∀ v ∈ ({bSub, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
          w2Sub 2 3 (by decide)} : Finset NonTop4),
        tripleCollapse u ≠ v) u (hF hu) v hv heq
    rw [hCA_fac, hCB_fac, Derivation.leibniz, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (hnot_tr mA hmA_sub),
      pderiv_eq_zero_of_notMem_vars (hnot_tr mB hmB_sub)]
    simp only [smul_eq_mul, mul_zero, zero_add]
    ring

/-! ## 2. `S₁^{(1)}` and `S₁^{(2)}` factorizations from `φ₂` and `φ₃` -/

private def projPhi2L0 (w : InitialVertex 4) : NonTop4 :=
  if w = emptyInit then bSub
  else if w = w1Init 1 then w1Sub 0
  else if w = w1Init 2 then w1Sub 1
  else if w = w2Init 1 2 (by decide) then w2Sub 0 1 (by decide)
  else if w = w2Init 1 3 (by decide) then w2Sub 0 2 (by decide)
  else if w = w2Init 2 3 (by decide) then w2Sub 1 2 (by decide)
  else if w = w2Init 2 4 (by decide) then w2Sub 1 3 (by decide)
  else if w = edgeY5 0 4 (by decide) then w3Sub 3
  else if w = edgeY5 0 3 (by decide) then w3Sub 2
  else if w = edgeY5 0 2 (by decide) then w3Sub 1
  else if w = edgeY5 0 1 (by decide) then w3Sub 0
  else bSub

private def projPhi3L0 (w : InitialVertex 4) : NonTop4 :=
  if w = emptyInit then bSub
  else if w = w1Init 1 then w1Sub 0
  else if w = w1Init 3 then w1Sub 2
  else if w = w2Init 1 2 (by decide) then w2Sub 0 1 (by decide)
  else if w = w2Init 1 3 (by decide) then w2Sub 0 2 (by decide)
  else if w = w2Init 2 3 (by decide) then w2Sub 1 2 (by decide)
  else if w = w2Init 3 4 (by decide) then w2Sub 2 3 (by decide)
  else if w = edgeY5 0 4 (by decide) then w3Sub 3
  else if w = edgeY5 0 3 (by decide) then w3Sub 2
  else if w = edgeY5 0 2 (by decide) then w3Sub 1
  else if w = edgeY5 0 1 (by decide) then w3Sub 0
  else bSub

/-- Generic extraction of an `S₁^{(i)}` factorization `P|_{S₁^{(i)}} = h^{(i)} * (α_i x + β_i)`
from a transferred lower-`0` solve `B₀ * A_{mS} = B_{mS} * A₀` with `A₀ ≠ 0`. -/
private theorem exists_s1dir_factor_of_lower0_solve [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (φ : InitialVertex 4 → InitialVertex 4) (mS : Fin 5)
    (s1c : NonTop4 → NonTop4) (proj : InitialVertex 4 → NonTop4)
    (swEquiv : NonTop4 ≃ NonTop4)
    (hfacS : ∀ u : NonTop4, φ (lowerInitSub mS u) = φ (lowerInitSub mS (s1Collapse4 u)))
    (hfac0 : ∀ u : NonTop4, φ (lowerInitSub 0 u) = φ (lowerInitSub 0 (s1c u)))
    (hproj0 : ∀ u : NonTop4, proj (φ (lowerInitSub 0 u)) = s1c u)
    (hprojW : proj (φ (lowerInitSub mS (w2Sub 1 2 (by decide)))) =
      swEquiv (w2Sub 1 2 (by decide)))
    (hA_mS_ne : rename φ (lowerA4 (polyFn P) mS) ≠ 0)
    (hA0_ne : rename φ (lowerA4 (polyFn P) 0) ≠ 0)
    (hsolve : rename φ (lowerB4 (polyFn P) 0) * rename φ (lowerA4 (polyFn P) mS) =
      rename φ (lowerB4 (polyFn P) mS) * rename φ (lowerA4 (polyFn P) 0)) :
    ∃ hSi : MvPolynomial NonTop4 K, hSi ≠ 0 ∧
      rename s1c (topASub P) = hSi * rename swEquiv α ∧
      rename s1c (topBSub P) = hSi * rename swEquiv β := by
  have hMA := h.multiAffine
  have hfac_mS (R : MvPolynomial NonTop4 K) :
      rename (φ ∘ lowerInitSub mS) R =
        rename (φ ∘ lowerInitSub mS) (rename s1Collapse4 R) := by
    rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ hfacS u
  have hrenB (k : Fin 5) :
      rename φ (lowerB4 (polyFn P) k) = rename (φ ∘ lowerInitSub k) (topBSub P) := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
  rw [rename_lowerA4_eq hMA, hrenB 0, rename_lowerA4_eq hMA, hrenB mS,
    hfac_mS (topASub P), hfac_mS (topBSub P), hAeq, hBeq, map_mul, map_mul] at hsolve
  have hhS_ne : rename (φ ∘ lowerInitSub mS) hS ≠ 0 := by
    rw [rename_lowerA4_eq hMA, hfac_mS (topASub P), hAeq, map_mul] at hA_mS_ne
    exact left_ne_zero_of_mul hA_mS_ne
  have hcross : rename (φ ∘ lowerInitSub 0) (topBSub P) * rename (φ ∘ lowerInitSub mS) α =
      rename (φ ∘ lowerInitSub 0) (topASub P) * rename (φ ∘ lowerInitSub mS) β :=
    mul_left_cancel₀ hhS_ne (by linear_combination hsolve)
  have hpr := congrArg (rename proj) hcross
  rw [map_mul, map_mul, rename_rename, rename_rename, rename_rename, rename_rename] at hpr
  have h0_eq : proj ∘ (φ ∘ lowerInitSub 0) = s1c := funext hproj0
  have hα_pr : rename (proj ∘ (φ ∘ lowerInitSub mS)) α = rename swEquiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW; exact hprojW
  have hβ_pr : rename (proj ∘ (φ ∘ lowerInitSub mS)) β = rename swEquiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW; exact hprojW
  rw [h0_eq, hα_pr, hβ_pr] at hpr
  have hAs1_ne : rename s1c (topASub P) ≠ 0 := by
    intro h0; apply hA0_ne
    rw [rename_lowerA4_eq hMA]
    have hfac : rename (φ ∘ lowerInitSub 0) (topASub P) =
        rename (φ ∘ lowerInitSub 0) (rename s1c (topASub P)) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ hfac0 u
    rw [hfac, h0, map_zero]
  set αi := rename swEquiv α
  set βi := rename swEquiv β
  have hαi_ne : αi ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ swEquiv.injective)).mpr hα
  have hcopi : IsRelPrime αi βi := fun d hdα hdβ ↦ coprime_rename_of_equiv swEquiv hcop d hdα hdβ
  have hαi_dvd : αi ∣ rename s1c (topASub P) :=
    hcopi.dvd_of_dvd_mul_right ⟨rename s1c (topBSub P), by linear_combination -hpr⟩
  obtain ⟨hSi, hhSi_A⟩ := hαi_dvd
  have hhSi_ne : hSi ≠ 0 := by
    intro h0; apply hAs1_ne; rw [hhSi_A, h0, mul_zero]
  have hhSi_B : rename s1c (topBSub P) = hSi * βi := by
    refine mul_left_cancel₀ hαi_ne ?_
    calc αi * rename s1c (topBSub P)
        = rename s1c (topBSub P) * αi := by ring
      _ = rename s1c (topASub P) * βi := hpr
      _ = (αi * hSi) * βi := by rw [hhSi_A]
      _ = αi * (hSi * βi) := by ring
  exact ⟨hSi, hhSi_ne, by rw [hhSi_A, mul_comm], hhSi_B⟩

/-- **Transferred factorization on `S₁^{(1)}` in Class `(A-nc)`:**
`P|_{S₁^{(1)}} = hS1 * (α(W^{(1)}) x + β(W^{(1)}))` with `hS1 ≠ 0` and the exact same Möbius `μ`. -/
theorem exists_s1dir1_factor_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β) :
    ∃ hS1 : MvPolynomial NonTop4 K, hS1 ≠ 0 ∧
      rename s1Collapse1 (topASub P) = hS1 * rename swapW12W02Equiv α ∧
      rename s1Collapse1 (topBSub P) = hS1 * rename swapW12W02Equiv β := by
  have hα_subA : α.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have hβ_subA : β.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hA2_ne : rename phi2Collapse5 (lowerA4 (polyFn P) 2) ≠ 0 := by
    rw [rename_lowerA4_eq h.multiAffine]
    exact lower_rename_ne_zero_of_fac phi2_lower_facS2 collEmb_phi2S2_injective hAS
  exact exists_s1dir_factor_of_lower0_solve h hhS hα hcop hα_subW hβ_subW hAeq hBeq
    phi2Collapse5 2 s1Collapse1 projPhi2L0 swapW12W02Equiv
    (by decide) (by decide) (by decide) (by decide) hA2_ne
    (phi2_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc)
    (phi2_lower0_solve_of_classAnc h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc)

/-- **Transferred factorization on `S₁^{(2)}` in Class `(A-nc)`:**
`P|_{S₁^{(2)}} = hS2 * (α(W^{(2)}) x + β(W^{(2)}))` with `hS2 ≠ 0` and the exact same Möbius `μ`. -/
theorem exists_s1dir2_factor_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β) :
    ∃ hS2 : MvPolynomial NonTop4 K, hS2 ≠ 0 ∧
      rename s1Collapse2 (topASub P) = hS2 * rename swapW12W01Equiv α ∧
      rename s1Collapse2 (topBSub P) = hS2 * rename swapW12W01Equiv β := by
  have hα_subA : α.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have hβ_subA : β.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hA3_ne : rename phi3Collapse5 (lowerA4 (polyFn P) 3) ≠ 0 := by
    rw [rename_lowerA4_eq h.multiAffine]
    exact lower_rename_ne_zero_of_fac phi3_lower_facS3 collEmb_phi3_S3_injective hAS
  exact exists_s1dir_factor_of_lower0_solve h hhS hα hcop hα_subW hβ_subW hAeq hBeq
    phi3Collapse5 3 s1Collapse2 projPhi3L0 swapW12W01Equiv
    (by decide) (by decide) (by decide) (by decide) hA3_ne
    (phi3_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc)
    (phi3_lower0_solve_of_classAnc h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc)

/-! ## 3. Placement `φ₄` → `S₁^{(3)}` factorization (no `revDirPoly`) -/

/-- Placement `φ₄`: `a₁ = a₂ = a₃` and `a₁₂ = a₁₃ = a₂₃`. Lower `4` lies on `S₁`, lower `0` lies
on `S₁^{(3)}`, and lowers `1, 2, 3` lie on `H₁₂`. -/
def phi4Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 2 ∨ w = w1Init 3 then w1Init 1
  else if w = w2Init 1 3 (by decide) ∨ w = w2Init 2 3 (by decide) then w2Init 1 2 (by decide)
  else w

private theorem phi4_lower_fac12 : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 → ∀ u : NonTop4,
    phi4Collapse5 (lowerInitSub k u) = collEmb phi4Collapse5 h12Collapse k (h12Collapse u) := by decide

private theorem collEmb_phi4_12_injective : ∀ k : Fin 5, k = 1 ∨ k = 2 ∨ k = 3 →
    Injective (collEmb phi4Collapse5 h12Collapse k) := by decide

private theorem phi4_lower_facS4 : ∀ u : NonTop4,
    phi4Collapse5 (lowerInitSub 4 u) = collEmb phi4Collapse5 s1Collapse4 4 (s1Collapse4 u) := by decide

private theorem phi4_lower_facS4_id : ∀ u : NonTop4,
    phi4Collapse5 (lowerInitSub 4 u) = phi4Collapse5 (lowerInitSub 4 (s1Collapse4 u)) := by decide

private theorem collEmb_phi4_S4_injective :
    Injective (collEmb phi4Collapse5 s1Collapse4 4) := by decide

private theorem phi4_upper0_ne_e01 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    phi4Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

private theorem phi4_upper1_ne_e01 : ∀ (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    phi4Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 0 1 (by decide) := by decide

private theorem phi4_lower_ne_e01 : ∀ k : Fin 5, k ≠ 1 → k ≠ 0 → ∀ u : NonTop4,
    phi4Collapse5 (lowerInitSub k u) ≠ edgeY5 0 1 (by decide) := by decide

private theorem phi4_lower1_e01_iff : ∀ u : NonTop4,
    phi4Collapse5 (lowerInitSub 1 u) = edgeY5 0 1 (by decide) ↔ u = w3Sub 0 := by decide

private def inclPhi4Up0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    phi4Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 2
  else if u = w3Sub 2 then w1Init 3
  else w1Init 4

private def projPhi4L0 (w : InitialVertex 4) : NonTop4 :=
  if w = emptyInit then bSub
  else if w = w1Init 1 then w1Sub 0
  else if w = w1Init 4 then w1Sub 3
  else if w = w2Init 1 2 (by decide) then w2Sub 0 1 (by decide)
  else if w = w2Init 1 4 (by decide) then w2Sub 0 3 (by decide)
  else if w = w2Init 2 4 (by decide) then w2Sub 1 3 (by decide)
  else if w = w2Init 3 4 (by decide) then w2Sub 2 3 (by decide)
  else if w = edgeY5 0 4 (by decide) then w3Sub 3
  else if w = edgeY5 0 3 (by decide) then w3Sub 2
  else if w = edgeY5 0 2 (by decide) then w3Sub 1
  else if w = edgeY5 0 1 (by decide) then w3Sub 0
  else bSub

private theorem phi4_lowerA_ne_zero_1234_of_topA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    (k : Fin 5) (hk : k ≠ 0) :
    rename phi4Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
  have hMA := h.multiAffine
  have hA12 : rename h12Collapse (topASub P) ≠ 0 := fun h0 ↦
    h12Alive_y0 h (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  fin_cases k
  · exact absurd rfl hk
  · dsimp only; rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi4_lower_fac12 1 (Or.inl rfl))
      (collEmb_phi4_12_injective 1 (Or.inl rfl)) hA12
  · dsimp only; rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi4_lower_fac12 2 (Or.inr (Or.inl rfl)))
      (collEmb_phi4_12_injective 2 (Or.inr (Or.inl rfl))) hA12
  · dsimp only; rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac (phi4_lower_fac12 3 (Or.inr (Or.inr rfl)))
      (collEmb_phi4_12_injective 3 (Or.inr (Or.inr rfl))) hA12
  · dsimp only; rw [rename_lowerA4_eq hMA]
    exact lower_rename_ne_zero_of_fac phi4_lower_facS4 collEmb_phi4_S4_injective hAS

/-- Astra Lemma 7 on `φ₄`, slot `upSlot 0 1` (`y₀`). -/
theorem phi4_clearedUpperW0_y0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    clearedUpperW P phi4Collapse5 0 (upSlot 0 1) ≠ 0 := by
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  exact clearedUpperW0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    phi4Collapse5 4 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    phi4_lower_facS4_id (w1Init 1) (w2Init 1 2 (by decide)) (by decide) (by decide) (by decide)
    (edgeY5 0 2 (by decide)) (edgeY5 0 3 (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    inclPhi4Up0 (fun u hw ↦ by unfold inclPhi4Up0; rw [dite_eq_left hw])
    (by decide) (by decide) (phi4_lowerA_ne_zero_1234_of_topA h hAS)
    (lower_rename_ne_zero_of_fac (phi4_lower_fac12 2 (Or.inr (Or.inl rfl)))
      (collEmb_phi4_12_injective 2 (Or.inr (Or.inl rfl))) (h12Alive_y0 h))
    (lower_rename_ne_zero_of_fac (phi4_lower_fac12 3 (Or.inr (Or.inr rfl)))
      (collEmb_phi4_12_injective 3 (Or.inr (Or.inr rfl))) (h12Alive_y0 h))

private theorem phi4_upper1_zero_at_Z4_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧ ∀ a : InitialData 4 K, eval a G ≠ 0 →
      eval (update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0) (lowerZ P phi4Collapse5 a 4))
        (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0) (lowerZ P phi4Collapse5 a 4))
        (topBSub P) = 0 := by
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  obtain ⟨hΛ12A, hΛ12B⟩ :=
    s1_lambda12_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set αg := rename (phi4Collapse5 ∘ lowerInitSub 4) α
  set βg := rename (phi4Collapse5 ∘ lowerInitSub 4) β
  have hαg_ne : αg ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi4Collapse5 ∘ lowerInitSub 4) (s1ClassAVars : Set NonTop4) := by
      intro x hx y hy hxy
      exact (by decide : ∀ x ∈ s1ClassAVars, ∀ y ∈ s1ClassAVars,
        (phi4Collapse5 ∘ lowerInitSub 4) x = (phi4Collapse5 ∘ lowerInitSub 4) y → x = y)
        x hx y hy hxy
    exact hα (rename_eq_zero_of_injOn_vars hα_sub hinj h0)
  have hA4_ne : rename phi4Collapse5 (lowerA4 (polyFn P) 4) ≠ 0 :=
    phi4_lowerA_ne_zero_1234_of_topA h hAS 4 (by decide)
  refine ⟨αg * rename phi4Collapse5 (lowerA4 (polyFn P) 4), mul_ne_zero hαg_ne hA4_ne, fun a ha ↦ ?_⟩
  rw [map_mul] at ha
  have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp ha).1
  have hA4a : eval (a ∘ phi4Collapse5) (lowerA4 (polyFn P) 4) ≠ 0 := by
    have := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at this
  have hfac4 (R : MvPolynomial NonTop4 K) :
      rename (phi4Collapse5 ∘ lowerInitSub 4) R =
        rename (phi4Collapse5 ∘ lowerInitSub 4) (rename s1Collapse4 R) := by
    rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ phi4_lower_facS4_id u
  have hZ4 : lowerZ P phi4Collapse5 a 4 = -eval a βg / eval a αg := by
    have hAe : eval (a ∘ phi4Collapse5) (lowerA4 (polyFn P) 4) =
        eval a (rename (phi4Collapse5 ∘ lowerInitSub 4) hS) * eval a αg := by
      rw [← eval_rename, rename_lowerA4_eq hMA, hfac4, hAeq, map_mul, map_mul]
    have hBe : eval (a ∘ phi4Collapse5) (lowerB4 (polyFn P) 4) =
        eval a (rename (phi4Collapse5 ∘ lowerInitSub 4) hS) * eval a βg := by
      rw [← eval_rename, lowerB4_eq_rename_topBSub hMA, rename_rename, hfac4, hBeq, map_mul, map_mul]
    have hhSa : eval a (rename (phi4Collapse5 ∘ lowerInitSub 4) hS) ≠ 0 :=
      left_ne_zero_of_mul (hAe ▸ hA4a)
    unfold lowerZ; rw [hAe, hBe]; field_simp [hhSa, hαa]
  set g := collapseUpperProf P phi4Collapse5 a 1
  have hg_h12 : g ∘ h12Collapse = g := by
    funext u
    by_cases hu : u = w1Sub 2
    · subst hu
      have h12 : h12Collapse (w1Sub 2) = w1Sub 1 := by decide
      have hw1 : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 1).1) < 4 := by decide
      have hw2 : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 2).1) < 4 := by decide
      have heq : phi4Collapse5 ⟨Fin.insertNth 1 true (w1Sub 1).1, hw1⟩ =
          phi4Collapse5 ⟨Fin.insertNth 1 true (w1Sub 2).1, hw2⟩ :=
        (by decide : phi4Collapse5 ⟨Fin.insertNth 1 true (w1Sub 1).1, by decide⟩ =
          phi4Collapse5 ⟨Fin.insertNth 1 true (w1Sub 2).1, by decide⟩)
      simp only [comp_apply, h12, g, collapseUpperProf, hw1, hw2, ↓reduceDIte, heq]
    · have hfix : h12Collapse u = u :=
        (by decide : ∀ u : NonTop4, u ≠ w1Sub 2 → h12Collapse u = u) u hu
      simp only [comp_apply, hfix]
  have hg_y3 : g (w3Sub 3) = lowerZ P phi4Collapse5 a 4 := by
    have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
    simp only [g, collapseUpperProf, hnot, ↓reduceDIte, hm]; rfl
  have hmap12 :
      phi4Collapse5 ⟨Fin.insertNth (1 : Fin 5) true bSub.1, by decide⟩ =
        phi4Collapse5 (lowerInitSub 4 (w1Sub 1)) ∧
      phi4Collapse5 ⟨Fin.insertNth (1 : Fin 5) true (w1Sub 1).1, by decide⟩ =
        phi4Collapse5 (lowerInitSub 4 (w2Sub 1 2 (by decide))) := by decide
  have hg_eval_shift (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ s1ClassAVars) :
      eval g (rename shiftS1ToH13 F) = eval a (rename (phi4Collapse5 ∘ lowerInitSub 4) F) := by
    rw [eval_rename, eval_rename]
    refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
    have hmem := hF hv
    simp only [s1ClassAVars, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · simp only [comp_apply, shiftS1ToH13, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true bSub.1) < 4 := by decide
      simp only [hw, ↓reduceDIte]; exact congrArg a hmap12.1
    · have hne : w2Sub 1 2 (by decide) ≠ w1Sub 1 := by decide
      simp only [comp_apply, shiftS1ToH13, hne, ↓reduceIte, g, collapseUpperProf]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (w1Sub 1).1) < 4 := by decide
      simp only [hw, ↓reduceDIte]; exact congrArg a hmap12.2
  have hg_α : eval g (rename shiftS1ToH13 α) = eval a αg := hg_eval_shift α hα_sub
  have hg_β : eval g (rename shiftS1ToH13 β) = eval a βg := hg_eval_shift β hβ_sub
  have hupd_eq : update (update (g ∘ h12Collapse) (w3Sub 0)
      (-eval g (rename shiftS1ToH13 β) / eval g (rename shiftS1ToH13 α))) (w3Sub 3)
      (-eval g (rename shiftS1ToH13 β) / eval g (rename shiftS1ToH13 α)) =
      update g (w3Sub 0) (lowerZ P phi4Collapse5 a 4) := by
    rw [hg_h12, hg_α, hg_β, ← hZ4, ← hg_y3, update_comm (by decide : w3Sub 0 ≠ w3Sub 3),
      update_eq_self]
  constructor
  · have h1 := congrArg (MvPolynomial.eval g) hΛ12A
    rw [map_zero, eval_clearTwoSlots h12Collapse (by decide) _ _ (hAdeg _) (hAdeg _) g
      (hg_α ▸ hαa), hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hg_α ▸ hαa))
  · have h1 := congrArg (MvPolynomial.eval g) hΛ12B
    rw [map_zero, eval_clearTwoSlots h12Collapse (by decide) _ _ (hBdeg _) (hBdeg _) g
      (hg_α ▸ hαa), hupd_eq] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hg_α ▸ hαa))

private theorem phi4_upper1_ne_sweep : ∀ (j : Fin 2) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
    phi4Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩ ≠
      (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] : Fin 2 → InitialVertex 4) j := by
  intro j; fin_cases j <;> decide

private theorem phi4_upper1_sweep_tri : ∀ (i j : Fin 2), i < j → ∀ u : NonTop4,
    phi4Collapse5 (lowerInitSub ((![2, 3] : Fin 2 → Fin 5) i) u) ≠
      (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] : Fin 2 → InitialVertex 4) j := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem phi4_upper1_sweep_fixed : ∀ (m : Fin 5), m ≠ 1 →
    (∀ j : Fin 2, (![2, 3] : Fin 2 → Fin 5) j ≠ m) →
    ∀ (j : Fin 2) (u : NonTop4),
      phi4Collapse5 (lowerInitSub m u) ≠
        (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] : Fin 2 → InitialVertex 4) j := by
  intro m hm hmk j
  have h04 : m = 0 ∨ m = 4 := by
    have h2 := hmk 0; have h3 := hmk 1
    exact (by decide : ∀ m : Fin 5, m ≠ 1 → (2 : Fin 5) ≠ m → (3 : Fin 5) ≠ m →
      m = 0 ∨ m = 4) m hm h2 h3
  rcases h04 with rfl | rfl <;> fin_cases j <;> decide

private theorem phi4_upper1_sweep_slot : ∀ (j : Fin 2) (u : NonTop4),
    phi4Collapse5 (lowerInitSub ((![2, 3] : Fin 2 → Fin 5) j) u) =
      (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] : Fin 2 → InitialVertex 4) j ↔
    u = w3Sub 1 := by
  intro j; fin_cases j <;> decide

private theorem false_of_phi4_upper1_line_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
    (hline : ∀ a : InitialData 4 K, eval a G ≠ 0 → ∀ c : K,
      eval (update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0) c) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0) c) (topBSub P) = 0) :
    False := by
  have hMA := h.multiAffine
  set k : Fin 2 → Fin 5 := ![2, 3]
  set v : Fin 2 → InitialVertex 4 := ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)]
  have hA_k (j : Fin 2) : rename phi4Collapse5 (lowerA4 (polyFn P) (k j)) ≠ 0 :=
    phi4_lowerA_ne_zero_1234_of_topA h hAS (k j) (by fin_cases j <;> decide)
  have hNC (j : Fin 2) : lowerNC P phi4Collapse5 (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA phi4Collapse5 (k j) (v j) (w3Sub 1) (phi4_upper1_sweep_slot j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · dsimp only [k]
      exact lower_rename_ne_zero_of_fac (phi4_lower_fac12 2 (Or.inr (Or.inl rfl)))
        (collEmb_phi4_12_injective 2 (Or.inr (Or.inl rfl))) (h12Alive_y1 h)
    · dsimp only [k]
      exact lower_rename_ne_zero_of_fac (phi4_lower_fac12 3 (Or.inr (Or.inr rfl)))
        (collEmb_phi4_12_injective 3 (Or.inr (Or.inr rfl))) (h12Alive_y1 h)
  have hW_c (c : K) (a : InitialData 4 K) (ha : eval a G ≠ 0) :
      eval (collapseUpperProf P phi4Collapse5 a 1)
        (aeval (fun w ↦ if w = w3Sub 0 then C c else X w) (wronskianSub P (w3Sub 3))) = 0 := by
    obtain ⟨hAc, hBc⟩ := hline a ha c
    set g := collapseUpperProf P phi4Collapse5 a 1
    have hsub_ev : (fun w ↦ eval g (if w = w3Sub 0 then (C c : MvPolynomial NonTop4 K) else X w)) =
        update g (w3Sub 0) c := by
      funext w; by_cases hw : w = w3Sub 0
      · subst hw; simp
      · simp [hw]
    rw [eval_aeval_eq, hsub_ev, wronskianSub, map_sub, map_mul, map_mul, hAc, hBc]; ring
  set Gtot := G * (∏ j : Fin 2, rename phi4Collapse5 (lowerA4 (polyFn P) (k j))) *
    (∏ j : Fin 2, lowerNC P phi4Collapse5 (k j) (v j) 0 1)
  have hGtot_ne : Gtot ≠ 0 :=
    mul_ne_zero (mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_k j))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hsw_all (a : InitialData 4 K) (ha : eval a Gtot ≠ 0) (c : K) (z : Fin 5 → K)
      (hz0 : z 0 = lowerZ P phi4Collapse5 a 0) (hz4 : z 4 = lowerZ P phi4Collapse5 a 4) :
      eval (update (sweepProf phi4Collapse5 a 1 z) (w3Sub 0) c) (wronskianSub P (w3Sub 3)) = 0 := by
    have hzf : ∀ m : Fin 5, m ≠ 1 → (∀ j, k j ≠ m) → z m = lowerZ P phi4Collapse5 a m := by
      intro m hm hmk
      have h04 : m = 0 ∨ m = 4 :=
        (by decide : ∀ m : Fin 5, m ≠ 1 → (2 : Fin 5) ≠ m → (3 : Fin 5) ≠ m →
          m = 0 ∨ m = 4) m hm (hmk 0) (hmk 1)
      rcases h04 with rfl | rfl
      · exact hz0
      · exact hz4
    have h1 := eval_sweepProf_eq_zero_of_sweepN_fixed hMA phi4Collapse5 1 k (by decide) (by decide)
      v phi4_upper1_ne_sweep phi4_upper1_sweep_tri phi4_upper1_sweep_fixed G
      (fun _ ↦ 0) (fun _ ↦ 1)
      (aeval (fun w ↦ if w = w3Sub 0 then C c else X w) (wronskianSub P (w3Sub 3)))
      (fun a' ha' _ ↦ hW_c c a' ha') a ha z hzf
    rw [eval_aeval_eq] at h1
    have hsub : (fun w ↦ eval (sweepProf phi4Collapse5 a 1 z)
        (if w = w3Sub 0 then (C c : MvPolynomial NonTop4 K) else X w)) =
        update (sweepProf phi4Collapse5 a 1 z) (w3Sub 0) c := by
      funext w; by_cases hw : w = w3Sub 0
      · subst hw; simp
      · simp [hw]
    rwa [hsub] at h1
  let incl1 : NonTop4 → InitialVertex 4 := fun u ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
      phi4Collapse5 ⟨Fin.insertNth 1 true u.1, hw⟩
    else if u = w3Sub 0 then emptyInit
    else if u = w3Sub 1 then w1Init 0
    else if u = w3Sub 2 then w1Init 2
    else w1Init 3
  have hren0 : rename incl1 (wronskianSub P (w3Sub 3)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGtot_ne fun a ha ↦ ?_
    rw [eval_rename]
    let z : Fin 5 → K := fun m ↦
      if m = 0 then lowerZ P phi4Collapse5 a 0
      else if m = 4 then lowerZ P phi4Collapse5 a 4
      else if m = 2 then a (incl1 (w3Sub 1))
      else a (incl1 (w3Sub 2))
    have h0 := hsw_all a ha (a (incl1 (w3Sub 0))) z (by simp [z]) (by simp [z])
    have heq_on (x : K) :
        update (a ∘ incl1) (w3Sub 3) x =
          update (update (sweepProf phi4Collapse5 a 1 z) (w3Sub 0) (a (incl1 (w3Sub 0)))) (w3Sub 3) x := by
      funext u
      by_cases hu3 : u = w3Sub 3
      · subst hu3; rw [update_self, update_self]
      · rw [update_of_ne hu3, update_of_ne hu3]
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
        · have hu0 : u ≠ w3Sub 0 :=
            (by decide : ∀ v : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
              v ≠ w3Sub 0) u hw
          rw [update_of_ne hu0]; unfold sweepProf; simp only [hw, ↓reduceDIte, comp_apply, incl1]
        · have hcase : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
              v ≠ w3Sub 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 := by decide
          rcases hcase u hw hu3 with rfl | rfl | rfl
          · rw [update_self]; rfl
          · rw [update_of_ne (by decide)]; unfold sweepProf
            have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
            have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
            simp only [hnot, ↓reduceDIte, hm, z]; rfl
          · rw [update_of_ne (by decide)]; unfold sweepProf
            have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
            have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
            simp only [hnot, ↓reduceDIte, hm, z]; rfl
    rw [eval_wronskianSub_two_point hMA (w3Sub 3), heq_on 0, heq_on 1,
      ← eval_wronskianSub_two_point hMA (w3Sub 3), h0]
  let proj1 : InitialVertex 4 → NonTop4 := fun w ↦
    if w = emptyInit then w3Sub 0
    else if w = w1Init 0 then w3Sub 1
    else if w = w1Init 1 then bSub
    else if w = w1Init 2 then w3Sub 2
    else if w = w1Init 3 then w3Sub 3
    else if w = w2Init 0 1 (by decide) then w1Sub 0
    else if w = w2Init 1 2 (by decide) then w1Sub 1
    else if w = w2Init 1 4 (by decide) then w1Sub 3
    else if w = edgeY5 3 4 (by decide) then w2Sub 0 1 (by decide)
    else if w = edgeY5 2 4 (by decide) then w2Sub 0 2 (by decide)
    else if w = edgeY5 2 3 (by decide) then w2Sub 0 3 (by decide)
    else if w = edgeY5 0 4 (by decide) then w2Sub 1 2 (by decide)
    else if w = edgeY5 0 3 (by decide) then w2Sub 1 3 (by decide)
    else if w = edgeY5 0 2 (by decide) then w2Sub 2 3 (by decide)
    else bSub
  have hcomp : proj1 ∘ incl1 = h12Collapse := funext (by decide)
  have h1 := congrArg (rename proj1) hren0
  rw [rename_rename, hcomp, map_zero] at h1
  exact h12Alive_y3 h h1

private theorem phi4_prof1_indep_e01 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (a : InitialData 4 K) (t : K) (u : NonTop4) (hu : u ≠ w3Sub 0) :
    collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 u =
      collapseUpperProf P phi4Collapse5 a 1 u := by
  unfold collapseUpperProf
  by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
  · simp only [hw, ↓reduceDIte]
    exact update_of_ne (phi4_upper1_ne_e01 u hw) t a
  · simp only [hw, ↓reduceDIte]
    set m := missCoord (Fin.insertNth (1 : Fin 5) true u.1)
    have hm0 : m ≠ 0 :=
      (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
        v ≠ w3Sub 0 → missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 0) u hw hu
    have hm1 : m ≠ 1 :=
      (by decide : ∀ v : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 →
        missCoord (Fin.insertNth (1 : Fin 5) true v.1) ≠ 1) u hw
    exact lowerZ_update_of_not_mem hMA phi4Collapse5 a m (edgeY5 0 1 (by decide)) t
      (phi4_lower_ne_e01 m hm1 hm0)

set_option maxHeartbeats 1200000 in
/-- **Lower `0` of `φ₄` has nonzero slope in Class `(A-nc)`.** -/
theorem phi4_lowerA0_ne_zero_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    rename phi4Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 := by
  intro hA0
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hA_succ (j : Fin 4) := phi4_lowerA_ne_zero_1234_of_topA h hAS j.succ (Fin.succ_ne_zero j)
  have hW1 : rename (phi4Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi4_lower_fac12 1 (Or.inl rfl))
      (collEmb_phi4_12_injective 1 (Or.inl rfl)) (h12Alive_y0 h)
  have hWup0 : clearedUpperW P phi4Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi4_clearedUpperW0_y0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA0_eval (a : InitialData 4 K) : eval (a ∘ phi4Collapse5) (lowerA4 (polyFn P) 0) = 0 := by
    have := congrArg (MvPolynomial.eval a) hA0; rwa [eval_rename, map_zero] at this
  set Gbase : MvPolynomial (InitialVertex 4) K :=
    (∏ j : Fin 4, rename phi4Collapse5 (lowerA4 (polyFn P) j.succ)) *
      rename (phi4Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
      clearedUpperW P phi4Collapse5 0 (upSlot 0 1)
  have hGbase_ne : Gbase ≠ 0 := mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_succ j) hW1) hWup0
  have hsplit_base (a : InitialData 4 K) (ha : eval a Gbase ≠ 0) :
      (∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi4Collapse5) (lowerA4 (polyFn P) k) ≠ 0) ∧
      eval (a ∘ phi4Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 ∧
      eval (collapseUpperProf P phi4Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    dsimp only [Gbase] at ha; rw [map_mul, map_mul, map_prod] at ha
    have hlow (k : Fin 5) (hk0 : k ≠ 0) : eval (a ∘ phi4Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hk0
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 j
        (Finset.mem_univ j)
      rwa [eval_rename] at h1
    refine ⟨hlow, ?_, ?_⟩
    · have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2; rwa [eval_rename] at h1
    · have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA phi4Collapse5 0 (upSlot 0 1) a hlow] at h1
      exact right_ne_zero_of_mul h1
  by_cases hB0 : rename phi4Collapse5 (lowerB4 (polyFn P) 0) = 0
  · have hB0_eval (a : InitialData 4 K) : eval (a ∘ phi4Collapse5) (lowerB4 (polyFn P) 0) = 0 := by
      have := congrArg (MvPolynomial.eval a) hB0; rwa [eval_rename, map_zero] at this
    refine false_of_phi4_upper1_line_zero h hAS Gbase hGbase_ne fun a ha c ↦ ?_
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a ha
    refine eq_zero_of_parallel_upper_mover hMA phi4Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi4_upper0_ne_e01
      (fun k hk0 hk1 ↦ phi4_lower_ne_e01 k hk1 hk0) (w3Sub 0) phi4_lower1_e01_iff
      (1 : MvPolynomial (InitialVertex 4) K) a (by simp) hlow_a hW1a hWup0a _ _ ?_
    intro t _ hlow_t
    have hc0 := c0_identity_collapse h phi4Collapse5 (j₀ := 0) (i := 1) (by decide)
      (update a (edgeY5 0 1 (by decide)) t) (hA0_eval _) (hB0_eval _)
      (fun j hj0 _ ↦ hlow_t j hj0) c
    rw [upSlot_one_zero] at hc0
    have hupd : update (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
        (w3Sub 0) c = update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0) c := by
      funext u
      by_cases hu : u = w3Sub 0
      · subst hu; rw [update_self, update_self]
      · rw [update_of_ne hu, update_of_ne hu, phi4_prof1_indep_e01 hMA a t u hu]
    rw [hupd] at hc0
    have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) 0 hlow_t
    have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) 0 hlow_t
    dsimp only at hEA hEB
    change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (upperA4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA
    change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (upperB4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB
    rw [hEA, hEB] at hc0
    have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
    refine mul_left_cancel₀ hprod_ne ?_
    linear_combination hc0
  · obtain ⟨G₄, hG₄, hZ4zero⟩ :=
      phi4_upper1_zero_at_Z4_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      Gbase * rename phi4Collapse5 (lowerB4 (polyFn P) 0) * G₄
    have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero hGbase_ne hB0) hG₄
    refine false_of_phi4_upper1_line_zero h hAS Gopen hGopen_ne fun a ha c ↦ ?_
    dsimp only [Gopen] at ha; rw [map_mul, map_mul, eval_rename] at ha
    obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit_base a (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hB0a : eval (a ∘ phi4Collapse5) (lowerB4 (polyFn P) 0) ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hG4a : eval a G₄ ≠ 0 := (mul_ne_zero_iff.mp ha).2
    have hpderiv :
        eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
        eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
      refine eq_zero_of_parallel_upper_mover hMA phi4Collapse5 (r₁ := 0) (m := 1) (by decide)
        (edgeY5 0 1 (by decide)) phi4_upper0_ne_e01
        (fun k hk0 hk1 ↦ phi4_lower_ne_e01 k hk1 hk0) (w3Sub 0) phi4_lower1_e01_iff
        (rename phi4Collapse5 (lowerB4 (polyFn P) 0)) a (by rwa [eval_rename]) hlow_a hW1a hWup0a
        _ _ ?_
      intro t hB0t hlow_t
      rw [eval_rename] at hB0t
      have hcross := congrArg (MvPolynomial.eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5))
        (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
      rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
      have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) 0 hlow_t
      have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) 0 hlow_t
      dsimp only at hEA0 hEB0
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (upperA4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA0
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (upperB4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB0
      have hEA1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (upperA4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topASub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperA4 h phi4Collapse5 1, ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi4Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topASub P) hAdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hEB1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (upperB4 (polyFn P) 1) =
          (-eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerB4 (polyFn P) 0)) *
            (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
              eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) k)) *
            eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) (topBSub P)) := by
        rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperB4 h phi4Collapse5 1, ← upSlot_one_zero]
        exact eval_clearedCollapseUpper_of_lowerA_zero phi4Collapse5 (r := 1) (j₀ := 0) (by decide)
          (topBSub P) hBdeg _ (hA0_eval _) (fun k _ hk0 ↦ hlow_t k hk0)
      have hpd_indep (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
          eval (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1)
              (pderiv (w3Sub 0) R) =
            eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 =
            update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi4Collapse5 (update a (edgeY5 0 1 (by decide)) t) 1 (w3Sub 0)) := by
          funext u; by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact phi4_prof1_indep_e01 hMA a t u hu
        rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hpd_indep _ (hAdeg _)] at hEA1
      rw [hpd_indep _ (hBdeg _)] at hEB1
      rw [hEA0, hEB0, hEA1, hEB1] at hcross
      have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
      have hprod1_ne : (∏ k ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
          eval (update a (edgeY5 0 1 (by decide)) t ∘ phi4Collapse5) (lowerA4 (polyFn P) k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ hlow_t k (Finset.mem_erase.mp hk).1
      have hfac_ne := mul_ne_zero hprod0_ne (mul_ne_zero (neg_ne_zero.mpr hB0t) hprod1_ne)
      refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hfac_ne)
      linear_combination -hcross
    obtain ⟨hzA, hzB⟩ := hZ4zero a hG4a
    exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hzA hpderiv.1 c,
      eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hzB hpderiv.2 c⟩

set_option maxHeartbeats 1200000 in
/-- **Transferred solve on `φ₄` in Class `(A-nc)`:** `B₀ * A₄ = B₄ * A₀` on `φ₄` (`Z₀ = Z₄`). -/
theorem phi4_lower0_solve_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) :
    rename phi4Collapse5 (lowerB4 (polyFn P) 0) * rename phi4Collapse5 (lowerA4 (polyFn P) 4) =
      rename phi4Collapse5 (lowerB4 (polyFn P) 4) * rename phi4Collapse5 (lowerA4 (polyFn P) 0) := by
  by_contra hne
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA0_ne := phi4_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  have hA_ne (k : Fin 5) : rename phi4Collapse5 (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk : k = 0
    · exact hk ▸ hA0_ne
    · exact phi4_lowerA_ne_zero_1234_of_topA h hAS k hk
  obtain ⟨G₄, hG₄, hZ4zero⟩ :=
    phi4_upper1_zero_at_Z4_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set D04 := rename phi4Collapse5 (lowerB4 (polyFn P) 0) * rename phi4Collapse5 (lowerA4 (polyFn P) 4) -
    rename phi4Collapse5 (lowerB4 (polyFn P) 4) * rename phi4Collapse5 (lowerA4 (polyFn P) 0)
  have hD04_ne : D04 ≠ 0 := sub_ne_zero.mpr hne
  have hW1 : rename (phi4Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    lower_rename_ne_zero_of_fac (phi4_lower_fac12 1 (Or.inl rfl))
      (collEmb_phi4_12_injective 1 (Or.inl rfl)) (h12Alive_y0 h)
  have hWup0 : clearedUpperW P phi4Collapse5 0 (upSlot 0 1) ≠ 0 :=
    phi4_clearedUpperW0_y0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  set Gaux := G₄ * D04 * rename phi4Collapse5 (lowerA4 (polyFn P) 0)
  have hGaux_ne : Gaux ≠ 0 := mul_ne_zero (mul_ne_zero hG₄ hD04_ne) hA0_ne
  set Gtot := (∏ k ∈ Finset.univ.erase (0 : Fin 5), rename phi4Collapse5 (lowerA4 (polyFn P) k)) *
    rename (phi4Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
    clearedUpperW P phi4Collapse5 0 (upSlot 0 1) * Gaux
  have hGtot_ne : Gtot ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_ne k) hW1) hWup0) hGaux_ne
  refine false_of_phi4_upper1_line_zero h hAS Gtot hGtot_ne fun a ha c ↦ ?_
  dsimp only [Gtot] at ha; rw [map_mul, map_mul, map_mul, map_prod, eval_rename] at ha
  have hlow_a : ∀ k : Fin 5, k ≠ 0 → eval (a ∘ phi4Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
    intro k hk
    have h1 := Finset.prod_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1 k
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    rwa [eval_rename] at h1
  have hW1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
  have hWup0a : eval (collapseUpperProf P phi4Collapse5 a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
    have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    rw [eval_clearedUpperW hMA phi4Collapse5 0 (upSlot 0 1) a hlow_a] at h1
    exact right_ne_zero_of_mul h1
  have hGauxa := (mul_ne_zero_iff.mp ha).2
  have hpderiv :
      eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
      eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
    refine eq_zero_of_parallel_upper_mover hMA phi4Collapse5 (r₁ := 0) (m := 1) (by decide)
      (edgeY5 0 1 (by decide)) phi4_upper0_ne_e01 (fun k hk0 hk1 ↦ phi4_lower_ne_e01 k hk1 hk0)
      (w3Sub 0) phi4_lower1_e01_iff Gaux a hGauxa hlow_a hW1a hWup0a _ _ ?_
    intro t hGauxt hlow_t
    set a' := update a (edgeY5 0 1 (by decide)) t
    dsimp only [Gaux] at hGauxt; rw [map_mul, map_mul] at hGauxt
    have hG4t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).1
    have hD04t := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxt).1).2
    have hA0t : eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) 0) ≠ 0 := by
      have := (mul_ne_zero_iff.mp hGauxt).2; rwa [eval_rename] at this
    have hlow_all (k : Fin 5) : eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) k) ≠ 0 := by
      by_cases hk : k = 0
      · exact hk ▸ hA0t
      · exact hlow_t k hk
    have hA4t := hlow_t 4 (by decide)
    have hZ_ne : lowerZ P phi4Collapse5 a' 0 - lowerZ P phi4Collapse5 a' 4 ≠ 0 := by
      intro h0; apply hD04t; dsimp only [D04]
      rw [map_sub, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename]
      have hZeq : lowerZ P phi4Collapse5 a' 0 = lowerZ P phi4Collapse5 a' 4 := sub_eq_zero.mp h0
      unfold lowerZ at hZeq
      have h1 := (div_eq_div_iff hA0t hA4t).mp hZeq
      linear_combination -h1
    obtain ⟨hzA, hzB⟩ := hZ4zero a' hG4t
    have hprof1_y0 : collapseUpperProf P phi4Collapse5 a' 1 (w3Sub 0) = lowerZ P phi4Collapse5 a' 0 := by
      unfold collapseUpperProf
      have hnot : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
      simp only [hnot, ↓reduceDIte, hm]; rfl
    have hlin_fac (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1)
        (hz : eval (update (collapseUpperProf P phi4Collapse5 a' 1) (w3Sub 0)
          (lowerZ P phi4Collapse5 a' 4)) R = 0) :
        eval (collapseUpperProf P phi4Collapse5 a' 1) R =
          (lowerZ P phi4Collapse5 a' 0 - lowerZ P phi4Collapse5 a' 4) *
            eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) R) := by
      have h1 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi4Collapse5 a' 1)
        (lowerZ P phi4Collapse5 a' 0)
      rw [← hprof1_y0, update_eq_self] at h1
      have h2 := eval_update_of_degreeOf_le_one hR (collapseUpperProf P phi4Collapse5 a' 1)
        (lowerZ P phi4Collapse5 a' 4)
      rw [hz] at h2
      have hpd_eq : eval (collapseUpperProf P phi4Collapse5 a' 1) (pderiv (w3Sub 0) R) =
          eval (collapseUpperProf P phi4Collapse5 a 1) (pderiv (w3Sub 0) R) := by
        have hEq : collapseUpperProf P phi4Collapse5 a' 1 =
            update (collapseUpperProf P phi4Collapse5 a 1) (w3Sub 0)
              (collapseUpperProf P phi4Collapse5 a' 1 (w3Sub 0)) := by
          funext u; by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self]
          · rw [update_of_ne hu]; exact phi4_prof1_indep_e01 hMA a t u hu
        rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
      rw [hprof1_y0, hpd_eq] at h1; rw [hpd_eq] at h2
      linear_combination h1 - h2
    have hcross := congrArg (MvPolynomial.eval (a' ∘ phi4Collapse5))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
    rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
    have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi4Collapse5) 0 (fun k _ ↦ hlow_all k)
    have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi4Collapse5) 0 (fun k _ ↦ hlow_all k)
    have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA (a' ∘ phi4Collapse5) 1 (fun k _ ↦ hlow_all k)
    have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA (a' ∘ phi4Collapse5) 1 (fun k _ ↦ hlow_all k)
    dsimp only at hEA0 hEB0 hEA1 hEB1
    change eval (a' ∘ phi4Collapse5) (upperA4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi4Collapse5 a' 0) (topASub P) at hEA0
    change eval (a' ∘ phi4Collapse5) (upperB4 (polyFn P) 0) =
      (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi4Collapse5 a' 0) (topBSub P) at hEB0
    change eval (a' ∘ phi4Collapse5) (upperA4 (polyFn P) 1) =
      (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi4Collapse5 a' 1) (topASub P) at hEA1
    change eval (a' ∘ phi4Collapse5) (upperB4 (polyFn P) 1) =
      (∏ j ∈ Finset.univ.erase (1 : Fin 5), eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) *
        eval (collapseUpperProf P phi4Collapse5 a' 1) (topBSub P) at hEB1
    rw [hlin_fac _ (hAdeg _) hzA] at hEA1
    rw [hlin_fac _ (hBdeg _) hzB] at hEB1
    rw [hEA0, hEB0, hEA1, hEB1] at hcross
    have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
        eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
    have hprod1_ne : (∏ j ∈ Finset.univ.erase (1 : Fin 5),
        eval (a' ∘ phi4Collapse5) (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlow_all j
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hprod0_ne hprod1_ne) hZ_ne) ?_
    linear_combination -hcross
  have hG4a : eval a G₄ ≠ 0 := by
    dsimp only [Gaux] at hGauxa; rw [map_mul, map_mul] at hGauxa
    exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGauxa).1).1
  obtain ⟨hzA, hzB⟩ := hZ4zero a hG4a
  exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ _ hzA hpderiv.1 c,
    eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ _ hzB hpderiv.2 c⟩

/-- **Transferred factorization on `S₁^{(3)}` in Class `(A-nc)` (without `revDirPoly`):**
`P|_{S₁^{(3)}} = hS3 * (α(W^{(3)}) x + β(W^{(3)}))` with `hS3 ≠ 0` and the exact same Möbius `μ`. -/
theorem exists_s1dir3_factor_of_classAnc [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_subW : α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hβ_subW : β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4))
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β) :
    ∃ hS3 : MvPolynomial NonTop4 K, hS3 ≠ 0 ∧
      rename s1Collapse3 (topASub P) = hS3 * rename swapW12W01Equiv α ∧
      rename s1Collapse3 (topBSub P) = hS3 * rename swapW12W01Equiv β := by
  have hα_subA : α.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have hβ_subA : β.vars ⊆ s1ClassAVars := fun v hv ↦ by
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
  have hA4_ne : rename phi4Collapse5 (lowerA4 (polyFn P) 4) ≠ 0 :=
    phi4_lowerA_ne_zero_1234_of_topA h hAS 4 (by decide)
  exact exists_s1dir_factor_of_lower0_solve h hhS hα hcop hα_subW hβ_subW hAeq hBeq
    phi4Collapse5 4 s1Collapse3 projPhi4L0 swapW12W01Equiv
    phi4_lower_facS4_id (by decide) (by decide) (by decide) hA4_ne
    (phi4_lowerA0_ne_zero_of_classAnc h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc)
    (phi4_lower0_solve_of_classAnc h hhS hα hAeq hBeq hcop hα_subA hβ_subA hnc)

/-! ## 4. Strictly narrower `GapLeafBetaClassAncSubcaseIINarrow K` -/

/-- **Strictly narrower Class `(A-nc)` Subcase-II residual:**
Extends `GapLeafBetaClassAncSubcaseII K` with:
- Exact `H₂₃ → T₀` identity `rename tripleCollapse (MA, MB) = Q₂ Q₃ · (CA, CB)` and diagonal
  nonvanishing `rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0`,
- Unconditional deadness of `{b, w₁₂, w₁₃, w₂₃}` in `(CA, CB)` on `T₀`,
- When `MA ≠ 0`, exact 5-variable multiaffine coprime factorization `(MA, MB) = g · (mA, mB)`,
  `(CA, CB) = g' · rename tripleCollapse (mA, mB)` with `mA.vars, mB.vars ⊆ fiveSurvivingVars`,
  `rename s1Collapse4 g' = 0`, and `rename diagCollapse g' ≠ 0`,
- All four `S₁^{(i)}` factorizations (`i = 0, 1, 2, 3`) with the exact same Möbius `(α, β)`. -/
def GapLeafBetaClassAncSubcaseIINarrow (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
    ∀ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 → α ≠ 0 →
      (∀ q : MvPolynomial NonTop4 K, q ∣ α → q ∣ β → IsUnit q) →
      α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) →
      β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) →
      α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 →
      β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 →
      (α.vars.Nonempty ∨ β.vars.Nonempty) →
      rename s1Collapse4 (topASub P) = hS * α →
      rename s1Collapse4 (topBSub P) = hS * β →
      (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0 →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0 →
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 →
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 →
      clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 →
      clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 →
      ∀ CA CB MA MB : MvPolynomial NonTop4 K,
        (CA ≠ 0 ∨ CB ≠ 0) →
        clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
          (rename tripleCollapse (topASub P)) =
            (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA →
        clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
          (rename tripleCollapse (topBSub P)) =
            (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB →
        (MA ≠ 0 ∨ MB ≠ 0) →
        clearOneSlot pairCollapse23 (w3Sub 0)
          (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
            (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA →
        clearOneSlot pairCollapse23 (w3Sub 0)
          (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
            (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB →
        rename tripleCollapse MA =
          (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA →
        rename tripleCollapse MB =
          (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB →
        (rename diagCollapse CA ≠ 0 ∨ rename diagCollapse CB ≠ 0) →
        (MA ≠ 0 → ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
            w2Sub 2 3 (by decide)} : Finset NonTop4),
          pderiv v MA * MB - MA * pderiv v MB = 0) →
        (∀ v ∈ ({bSub, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide), w2Sub 2 3 (by decide)} :
            Finset NonTop4),
          pderiv v CA * CB - CA * pderiv v CB = 0) →
        (MA ≠ 0 → ∃ g g' mA mB : MvPolynomial NonTop4 K,
          g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
          MA = g * mA ∧ MB = g * mB ∧
          CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
          (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
          mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
          (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
          rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0) →
        ∀ hS1 hS2 hS3 : MvPolynomial NonTop4 K,
          hS1 ≠ 0 →
          rename s1Collapse1 (topASub P) = hS1 * rename swapW12W02Equiv α →
          rename s1Collapse1 (topBSub P) = hS1 * rename swapW12W02Equiv β →
          hS2 ≠ 0 →
          rename s1Collapse2 (topASub P) = hS2 * rename swapW12W01Equiv α →
          rename s1Collapse2 (topBSub P) = hS2 * rename swapW12W01Equiv β →
          hS3 ≠ 0 →
          rename s1Collapse3 (topASub P) = hS3 * rename swapW12W01Equiv α →
          rename s1Collapse3 (topBSub P) = hS3 * rename swapW12W01Equiv β →
          False

/-- **Strictly narrower reduction:**
`GapLeafBetaClassAncSubcaseIINarrow K → GapLeafBetaClassAncSubcaseII K`. -/
theorem gapLeafBetaClassAncSubcaseII_of_narrow [Infinite K]
    (hN : GapLeafBetaClassAncSubcaseIINarrow K) : GapLeafBetaClassAncSubcaseII K := by
  intro P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_subW hβ_subW hα_W hβ_W hnc hAeq hBeq
    hQ0_dvd hL23A hL23B hL13A hL13B hL12A hL12B CA CB MA MB hCAB_ne hCA_eq hCB_eq hMAB_ne
    hMA_eq hMB_eq hdead5
  obtain ⟨hMA_t0, hMB_t0, hCD_ne⟩ :=
    classAnc_subcaseII_h23_to_t0 h hα hα_subW hβ_subW hCA_eq hCB_eq hMA_eq hMB_eq
  have hdead4 := classAnc_subcaseII_t0_dead4 h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
    hQ0_dvd hL23A hL23B hCAB_ne hCA_eq hCB_eq hMA_eq hMB_eq hdead5
  have h5var : MA ≠ 0 → ∃ g g' mA mB : MvPolynomial NonTop4 K,
      g ≠ 0 ∧ g' ≠ 0 ∧ mA ≠ 0 ∧
      MA = g * mA ∧ MB = g * mB ∧
      CA = g' * rename tripleCollapse mA ∧ CB = g' * rename tripleCollapse mB ∧
      (∀ q, q ∣ mA → q ∣ mB → IsUnit q) ∧
      mA.vars ⊆ fiveSurvivingVars ∧ mB.vars ⊆ fiveSurvivingVars ∧
      (∀ v : NonTop4, mA.degreeOf v ≤ 1 ∧ mB.degreeOf v ≤ 1) ∧
      rename s1Collapse4 g' = 0 ∧ rename diagCollapse g' ≠ 0 :=
    fun hMA_ne ↦ classAnc_subcaseII_five_var_factor h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
      hQ0_dvd hL23A hL23B hCAB_ne hCA_eq hCB_eq hMA_eq hMB_eq hMA_ne (hdead5 hMA_ne)
  obtain ⟨hS1, hhS1_ne, hS1A, hS1B⟩ :=
    exists_s1dir1_factor_of_classAnc h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
  obtain ⟨hS2, hhS2_ne, hS2A, hS2B⟩ :=
    exists_s1dir2_factor_of_classAnc h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
  obtain ⟨hS3, hhS3_ne, hS3A, hS3B⟩ :=
    exists_s1dir3_factor_of_classAnc h hhS hα hcop hα_subW hβ_subW hnc hAeq hBeq
  exact hN P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_subW hβ_subW hα_W hβ_W hnc hAeq hBeq
    hQ0_dvd hL23A hL23B hL13A hL13B hL12A hL12B CA CB MA MB hCAB_ne hCA_eq hCB_eq hMAB_ne
    hMA_eq hMB_eq hMA_t0 hMB_t0 hCD_ne hdead5 hdead4 h5var hS1 hS2 hS3
    hhS1_ne hS1A hS1B hhS2_ne hS2A hS2B hhS3_ne hS3A hS3B

end LeafBetaH2SubcaseIINarrow

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
