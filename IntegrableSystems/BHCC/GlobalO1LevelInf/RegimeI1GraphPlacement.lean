module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.GraphPlacementEngine
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Rules

/-!
# The graph placement of Regime `I₁` (`RegimeI1GraphPlacement`, O1 lane L8w)

Placement `𝒢` of `docs/conjectures/o1-level-inf-l8t.md` §3.2 (and draft 1 of the round
`o1-regime-i1-alpha-graph-rule-20261129`): lower `0` of the data `d` is the profile of upper `1` of
a second data point `a'` in the placement `diagCollapse5`, with the slot of `Z₀` set to a free
value `c₀`. By the `α`-step (`A = B = 0` at those profiles, lane L8u) lower `0` of `d` is then a
point of `V(A, B)`.

Parameters `x : GPar → K`: `Sum.inl` gives `a'`, `Sum.inr` gives the entries of `d` outside lower
`0` and `c₀` (at the vertex `{2,3,4}`).

* `gKind`, `gData`: the data `d` as a function of `x`. Each vertex of `d` is a parameter, or the
  top `Z_m(a')` (`m ∈ {2,3,4}`) of a lower face of `a'`.
* `gData_comp_lower0`: lower `0` of `d` is the profile of upper `1` of `a'` with `c₀`.
* `gDep`, `gData_update_of_not_dep`, `gUp_update_of_not_dep`: which parameters move which entries.
* `gDen`, `gNum`, `gClr`: the common denominator `A₂ A₃ A₄ (a')` and the cleared form of a
  polynomial of `d` (`gClr_spec`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section RegimeI1GraphPlacement

variable {K : Type*} [Field K]

/-! ## 1. The placement -/

/-- Parameters: `Sum.inl` for `a'`, `Sum.inr` for the free entries of `d`. -/
abbrev GPar := InitialVertex 4 ⊕ InitialVertex 4

/-- Boolean equality on `GPar` (the derived `Sum` instance does not reduce under `decide`). -/
def gparEqB : GPar → GPar → Bool
  | Sum.inl a, Sum.inl b => decide (a = b)
  | Sum.inr a, Sum.inr b => decide (a = b)
  | _, _ => false

theorem gparEqB_iff (p q : GPar) : gparEqB p q = true ↔ p = q := by
  cases p <;> cases q <;> simp [gparEqB]

instance (priority := high) gparDecEq : DecidableEq GPar := fun p q ↦
  decidable_of_iff _ (gparEqB_iff p q)

/-- The slot of a vertex in lower `0` (drop coordinate `0`). -/
def low0Slot (v : InitialVertex 4) : NonTop4 :=
  if h : (fun i : Fin 4 ↦ v.1 i.succ) ≠ top4V then ⟨_, h⟩ else bSub

/-- The vertex `{2,3,4}` that carries `c₀`. -/
def c0V : InitialVertex 4 := edgeY5 0 1 (by decide)

/-- What the entry of `d` at a vertex is: a parameter, or the top `Z_m(a')`. -/
def gKind (v : InitialVertex 4) : GPar ⊕ Fin 5 :=
  if v.1 0 = false then
    if low0Slot v = upSlot 1 0 then Sum.inl (Sum.inr c0V)
    else if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true (low0Slot v).1) < 4 then
      Sum.inl (Sum.inl (diagCollapse5 ⟨_, hw⟩))
    else Sum.inr (missCoord (Fin.insertNth (1 : Fin 5) true (low0Slot v).1))
  else Sum.inl (Sum.inr v)

/-- The data `a'`. -/
def aPart (x : GPar → K) : InitialData 4 K := fun v ↦ x (Sum.inl v)

/-- The data `d` of the graph placement. -/
def gData (P : MvPolynomial (Vertex 4) K) (x : GPar → K) : InitialData 4 K := fun v ↦
  match gKind v with
  | Sum.inl p => x p
  | Sum.inr m => lowerZ P diagCollapse5 (aPart x) m

theorem aPart_update_inl (x : GPar → K) (e : InitialVertex 4) (t : K) :
    aPart (update x (Sum.inl e) t) = update (aPart x) e t := by
  funext w; unfold aPart
  by_cases hw : w = e
  · subst hw; simp
  · rw [update_of_ne hw, update_of_ne (fun h ↦ hw (Sum.inl_injective h))]

theorem aPart_update_inr (x : GPar → K) (e : InitialVertex 4) (t : K) :
    aPart (update x (Sum.inr e) t) = aPart x := by
  funext w; exact update_of_ne (Sum.inl_ne_inr) _ _

theorem gKind_lower0 (u : NonTop4) :
    (lowerInitSub 0 u).1 0 = false ∧ low0Slot (lowerInitSub 0 u) = u := by
  revert u; decide

theorem gKind_lower0_c0 : lowerInitSub 0 (upSlot 1 0) = c0V := by decide

theorem collapseUpperProf_upSlot (P : MvPolynomial (Vertex 4) K)
    (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K) {r m : Fin 5} (h : m ≠ r) :
    collapseUpperProf P φ a r (upSlot r m) = lowerZ P φ a m := by
  unfold collapseUpperProf lowerZ
  rw [dif_neg (not_lt_upSlot h), missCoord_upSlot h]

/-- **Lower `0` of `d` is the profile of upper `1` of `a'` with `c₀`.** -/
theorem gData_comp_lower0 (P : MvPolynomial (Vertex 4) K) (x : GPar → K) :
    gData P x ∘ lowerInitSub 0 =
      update (collapseUpperProf P diagCollapse5 (aPart x) 1) (upSlot 1 0) (x (Sum.inr c0V)) := by
  funext u
  obtain ⟨h0, hs⟩ := gKind_lower0 u
  simp only [Function.comp_apply, gData, gKind, h0, hs, if_true]
  by_cases hu : u = upSlot 1 0
  · subst hu; simp
  · rw [if_neg hu, update_of_ne hu]
    unfold collapseUpperProf
    split_ifs with hw
    · rfl
    · rfl


/-! ## 2. Which parameters move which entries -/

/-- The parameter `p` can move the entry of `d` at `w`. -/
def gDepB (w : InitialVertex 4) (p : GPar) : Bool :=
  match gKind w, p with
  | Sum.inl q, _ => decide (q = p)
  | Sum.inr m, Sum.inl e => decide (∃ u : NonTop4, diagCollapse5 (lowerInitSub m u) = e)
  | Sum.inr _, Sum.inr _ => false

theorem gData_update_of_not_dep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : GPar → K) {w : InitialVertex 4} {p : GPar} (t : K)
    (hw : gDepB w p = false) : gData P (update x p t) w = gData P x w := by
  unfold gData
  unfold gDepB at hw
  rcases hk : gKind w with q | m
  · rw [hk] at hw
    simp only [decide_eq_false_iff_not] at hw
    exact update_of_ne hw _ _
  · rw [hk] at hw
    rcases p with e | e
    · simp only [decide_eq_false_iff_not, not_exists] at hw
      simp only
      rw [aPart_update_inl]
      exact lowerZ_update_of_not_mem hMA diagCollapse5 _ m e t hw
    · simp only
      rw [aPart_update_inr]

theorem lowerZ_congr [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) {a b : InitialData 4 K} (m : Fin 5)
    (h : (a ∘ φ) ∘ lowerInitSub m = (b ∘ φ) ∘ lowerInitSub m) :
    lowerZ P φ a m = lowerZ P φ b m := by
  unfold lowerZ
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename,
    eval_rename, eval_rename, h]

/-- The profile of upper `r` of `d`. -/
def gUp (P : MvPolynomial (Vertex 4) K) (r : Fin 5) (x : GPar → K) : NonTop4 → K :=
  collapseUpperProf P id (gData P x) r

/-- The parameter `p` can move the slot `u` of upper `r` of `d`. -/
def upDepB (r : Fin 5) (u : NonTop4) (p : GPar) : Bool :=
  if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then gDepB ⟨_, hw⟩ p
  else decide (∃ u' : NonTop4,
    gDepB (lowerInitSub (missCoord (Fin.insertNth r true u.1)) u') p = true)

theorem gUp_update_of_not_dep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : GPar → K) {r : Fin 5} {u : NonTop4} {p : GPar} (t : K)
    (hu : upDepB r u p = false) : gUp P r (update x p t) u = gUp P r x u := by
  unfold gUp collapseUpperProf
  unfold upDepB at hu
  split_ifs with hw
  · rw [dif_pos hw] at hu
    exact gData_update_of_not_dep hMA x t hu
  · rw [dif_neg hw] at hu
    simp only [decide_eq_false_iff_not, not_exists, Bool.not_eq_true] at hu
    change lowerZ P id _ _ = lowerZ P id _ _
    refine lowerZ_congr hMA id _ (funext fun u' ↦ ?_)
    exact gData_update_of_not_dep hMA x t (hu u')

/-- The parameter at a pure slot of upper `r` of `d`. -/
def upPi (r : Fin 5) (u : NonTop4) : GPar :=
  if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
    (match gKind ⟨_, hw⟩ with
      | Sum.inl p => p
      | Sum.inr _ => Sum.inr c0V)
  else Sum.inr c0V

/-- The slot `u` of upper `r` of `d` is a parameter. -/
def upPure (r : Fin 5) (u : NonTop4) : Bool :=
  if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then (gKind ⟨_, hw⟩).isLeft else false

theorem gUp_pure {P : MvPolynomial (Vertex 4) K} (x : GPar → K) {r : Fin 5} {u : NonTop4}
    (h : upPure r u = true) : gUp P r x u = x (upPi r u) := by
  unfold upPure at h
  unfold gUp collapseUpperProf upPi
  split_ifs with hw
  · rw [dif_pos hw] at h
    rcases hk : gKind ⟨Fin.insertNth r true u.1, hw⟩ with q | m
    · simp only [id_eq, gData, hk]
    · rw [hk] at h; simp at h
  · rw [dif_neg hw] at h; simp at h

/-- The parameter at a pure slot of lower `j` of `d`. -/
def lowPi (j : Fin 5) (u : NonTop4) : GPar :=
  match gKind (lowerInitSub j u) with
  | Sum.inl p => p
  | Sum.inr _ => Sum.inr c0V

theorem gData_lower_pure {P : MvPolynomial (Vertex 4) K} (x : GPar → K) {j : Fin 5}
    {u : NonTop4} (h : (gKind (lowerInitSub j u)).isLeft = true) :
    gData P x (lowerInitSub j u) = x (lowPi j u) := by
  unfold gData lowPi
  rcases hk : gKind (lowerInitSub j u) with q | m
  · rfl
  · rw [hk] at h; simp at h

/-! ## 3. The common denominator and cleared polynomials -/

/-- The lowers of `a'` whose tops occur in `d`. -/
def gS : Finset (Fin 5) := {2, 3, 4}

theorem gKind_inr_mem : ∀ (v : InitialVertex 4) (m : Fin 5), gKind v = Sum.inr m → m ∈ gS := by
  decide

/-- A polynomial in `a'`, as a polynomial in the parameters. -/
def aRen (Q : MvPolynomial (InitialVertex 4) K) : MvPolynomial GPar K := rename Sum.inl Q

theorem eval_aRen (x : GPar → K) (Q : MvPolynomial (InitialVertex 4) K) :
    eval x (aRen Q) = eval (aPart x) Q := by
  unfold aRen; rw [eval_rename]; rfl

/-- `A_m(a')`. -/
def gLowA (P : MvPolynomial (Vertex 4) K) (m : Fin 5) : MvPolynomial GPar K :=
  aRen (rename diagCollapse5 (lowerA4 (polyFn P) m))

/-- `B_m(a')`. -/
def gLowB (P : MvPolynomial (Vertex 4) K) (m : Fin 5) : MvPolynomial GPar K :=
  aRen (rename diagCollapse5 (lowerB4 (polyFn P) m))

theorem eval_gLowA (P : MvPolynomial (Vertex 4) K) (x : GPar → K) (m : Fin 5) :
    eval x (gLowA P m) = eval (aPart x ∘ diagCollapse5) (lowerA4 (polyFn P) m) := by
  rw [gLowA, eval_aRen, eval_rename]

theorem eval_gLowB (P : MvPolynomial (Vertex 4) K) (x : GPar → K) (m : Fin 5) :
    eval x (gLowB P m) = eval (aPart x ∘ diagCollapse5) (lowerB4 (polyFn P) m) := by
  rw [gLowB, eval_aRen, eval_rename]

/-- The common denominator `A₂ A₃ A₄ (a')`. -/
def gDen (P : MvPolynomial (Vertex 4) K) : MvPolynomial GPar K := ∏ m ∈ gS, gLowA P m

/-- The numerators of the entries of `d`. -/
def gNum (P : MvPolynomial (Vertex 4) K) (v : InitialVertex 4) : MvPolynomial GPar K :=
  match gKind v with
  | Sum.inl p => X p * gDen P
  | Sum.inr m => -gLowB P m * ∏ l ∈ gS.erase m, gLowA P l

theorem gLowA_ne_zero_of_gDen {P : MvPolynomial (Vertex 4) K} {x : GPar → K}
    (hD : eval x (gDen P) ≠ 0) {m : Fin 5} (hm : m ∈ gS) : eval x (gLowA P m) ≠ 0 := by
  unfold gDen at hD; rw [map_prod] at hD
  exact Finset.prod_ne_zero_iff.mp hD m hm

theorem gData_eq_div {P : MvPolynomial (Vertex 4) K} {x : GPar → K}
    (hD : eval x (gDen P) ≠ 0) (v : InitialVertex 4) :
    gData P x v = eval x (gNum P v) / eval x (gDen P) := by
  unfold gData gNum
  rcases hk : gKind v with p | m
  · simp only
    rw [map_mul, eval_X, mul_div_cancel_right₀ _ hD]
  · simp only
    have hm := gKind_inr_mem v m hk
    have hsplit : eval x (gDen P) = eval x (gLowA P m) * eval x (∏ l ∈ gS.erase m, gLowA P l) := by
      unfold gDen; rw [← map_mul, Finset.mul_prod_erase _ _ hm]
    have hR : eval x (∏ l ∈ gS.erase m, gLowA P l) ≠ 0 := by
      intro h0; rw [hsplit, h0, mul_zero] at hD; exact hD rfl
    rw [hsplit, map_mul, map_neg, mul_div_mul_right _ _ hR, eval_gLowA, eval_gLowB]
    unfold lowerZ; ring

/-- The cleared form of a polynomial of `d`. -/
def gClr (P : MvPolynomial (Vertex 4) K) (Q : MvPolynomial (InitialVertex 4) K) :
    MvPolynomial GPar K :=
  (exists_cleared (gDen P) (gNum P) Q).choose_spec.choose

theorem gClr_spec (P : MvPolynomial (Vertex 4) K) (Q : MvPolynomial (InitialVertex 4) K) :
    ∃ n : ℕ, ∀ x : GPar → K, eval x (gDen P) ≠ 0 →
      eval x (gClr P Q) = eval x (gDen P) ^ n * eval (gData P x) Q := by
  obtain ⟨n, hn⟩ := (exists_cleared (gDen P) (gNum P) Q).choose_spec
  refine ⟨(exists_cleared (gDen P) (gNum P) Q).choose, fun x hx ↦ ?_⟩
  rw [gClr, (exists_cleared (gDen P) (gNum P) Q).choose_spec.choose_spec x hx]
  rw [show (fun s ↦ eval x (gNum P s) / eval x (gDen P)) = gData P x from
    funext fun v ↦ (gData_eq_div hx v).symm]

theorem eval_gData_ne_zero_of_gClr {P : MvPolynomial (Vertex 4) K}
    {Q : MvPolynomial (InitialVertex 4) K} {x : GPar → K} (hD : eval x (gDen P) ≠ 0)
    (h : eval x (gClr P Q) ≠ 0) : eval (gData P x) Q ≠ 0 := by
  obtain ⟨n, hn⟩ := gClr_spec P Q
  rw [hn x hD] at h; exact right_ne_zero_of_mul h

theorem eval_gData_eq_zero_of_gClr {P : MvPolynomial (Vertex 4) K}
    {Q : MvPolynomial (InitialVertex 4) K} (h0 : gClr P Q = 0) {x : GPar → K}
    (hD : eval x (gDen P) ≠ 0) : eval (gData P x) Q = 0 := by
  obtain ⟨n, hn⟩ := gClr_spec P Q
  have h1 := hn x hD
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hD)

/-- **Moving one parameter that is a single entry of `d`.** -/
theorem gData_update_single {P : MvPolynomial (Vertex 4) K} (x : GPar → K) {p : GPar}
    {w₀ : InitialVertex 4} (t : K) (hk : ∀ w, gKind w = Sum.inl p ↔ w = w₀)
    (hz : ∀ m ∈ gS, lowerZ P diagCollapse5 (aPart (update x p t)) m =
      lowerZ P diagCollapse5 (aPart x) m) :
    gData P (update x p t) = update (gData P x) w₀ t := by
  funext w
  by_cases hw : w = w₀
  · subst hw
    rw [update_self]; unfold gData
    rw [(hk w).mpr rfl]; simp
  · rw [update_of_ne hw]; unfold gData
    rcases hkw : gKind w with q | m
    · have hq : q ≠ p := fun h ↦ hw ((hk w).mp (by rw [hkw, h]))
      exact update_of_ne hq _ _
    · exact hz m (gKind_inr_mem w m hkw)

end RegimeI1GraphPlacement

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
