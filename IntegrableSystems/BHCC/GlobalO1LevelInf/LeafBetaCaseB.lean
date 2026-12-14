module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaSigmaFactor

/-!
# Stratum 5c with `y₀` alive on `S₁`: the residual divisibility (`LeafBetaCaseB`, O1 lane BETA)

Let `P` be an `AllDegCandidate` in Stratum 5c such that `y₀` is alive on `S₁` and the slots
`u₀, w₀₁, w₀₂, w₀₃` are dead on `S₁` (case (B) of `docs/conjectures/o1-level-inf-beta.md`; the second
hypothesis is the engine statement (E1), not kernel-checked). `exists_sigma_factor` gives an
irreducible common factor `γ` of `(A, B)` on `S₁` that vanishes on `Σ`. This module runs the graph
device on `γ` in the placement `φ₁`:

`stratum5c_caseB_factor`: `γ`, placed on lower `0`, divides `W_{y₁}(P)` on `H₂₃` in the coordinates
of one of the lowers `2, 3, 4`. So `y₁` is dead on a hypersurface of `H₂₃` through `S₁`.

All other outcomes of the two alternatives of the graph device are excluded: the first alternative
by `tripleAlive_y0` or `wronskianSub_ne_zero`, the second by `false_of_dvd_upper_of_graph` and
`dvd_prod_of_dvd_upper_sweep`; the divisibilities of slopes and of `W_{y₀}` restrict to `S₁`, where
`A ≢ 0` and `y₀` is alive.

This is Statement B1 of the dossier in case (B), in Lean, modulo the dead-slot hypothesis. It does
not prove `GapLeafBeta`: the divisibility of `W_{y₁}(P)|_{H₂₃}` is the residual class (3F).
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

section LeafBetaCaseB

variable {K : Type*} [Field K]

/-! ## 1. General lemmas -/

/-- **Second alternative, swept.** If `q` divides both cleared polynomials of upper `j₀` on `φ`,
the three lowers `k j ≠ j₀, i` are swept by vertices that are not in `q`, and `q` contains a
variable that is not a direct coordinate of upper `j₀`, then `q` divides the product of the slope
of lower `i`, the three swept slopes and the three slot Wronskians. -/
theorem dvd_prod_of_dvd_upper_sweep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ j₀)
    (hcover : ∀ m : Fin 5, m ≠ j₀ → m ≠ i → ∃ j, k j = m)
    (v : Fin 3 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth j₀ true u.1) < 4),
      φ ⟨Fin.insertNth j₀ true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ j j' : Fin 3, j < j' → ∀ u : NonTop4, φ (lowerInitSub (k j) u) ≠ v j')
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth j₀ true u.1) < 4} ↦
      φ ⟨Fin.insertNth j₀ true u.1.1, u.2⟩))
    {q : MvPolynomial (InitialVertex 4) K} {w₀ : InitialVertex 4}
    (hq : Irreducible q) (hqdeg : q.degreeOf w₀ = 1) (hvq : ∀ j, v j ∉ q.vars)
    (hUA : q ∣ rename φ (upperA4 (polyFn P) j₀)) (hUB : q ∣ rename φ (upperB4 (polyFn P) j₀))
    {w₂ : InitialVertex 4} (hw₂ : w₂ ∈ q.vars)
    (hw₂_up : ∀ (u : NonTop4) (hlt : Cube.weight (Fin.insertNth j₀ true u.1) < 4),
      φ ⟨Fin.insertNth j₀ true u.1, hlt⟩ ≠ w₂) :
    q ∣ rename φ (lowerA4 (polyFn P) i) * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j))) := by
  classical
  have hMA := h.multiAffine
  set σ : NonTop4 := upSlot j₀ i with hσ
  have hF_indep : ∀ m : Fin 5, m ≠ j₀ → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot j₀ m) c) (wronskianSub P σ) = eval g (wronskianSub P σ) := by
    intro m hmj hmk g c
    have hm : m = i := by
      by_contra hne
      obtain ⟨j, hj⟩ := hcover m hmj hne
      exact hmk j hj
    subst hm
    exact eval_update_wronskianSub_self hMA σ g c
  have hvan : ∀ a : InitialData 4 K, eval a q = 0 →
      eval a (rename φ (lowerA4 (polyFn P) i)) ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a j₀) (wronskianSub P σ) = 0 := by
    intro a haq hGi hlow
    rw [eval_rename] at hGi
    have hslopes : ∀ m : Fin 5, m ≠ j₀ → eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m hm
      by_cases hmi : m = i
      · subst hmi; exact hGi
      · obtain ⟨j, hj⟩ := hcover m hm hmi
        rw [← hj]; exact hlow j
    have hprodne : (∏ m ∈ Finset.univ.erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ hslopes m (Finset.mem_erase.mp hm).1
    have hUA' : eval (a ∘ φ) (upperA4 (polyFn P) j₀) = 0 := by
      obtain ⟨S, hS⟩ := hUA
      rw [← eval_rename, hS, map_mul, haq, zero_mul]
    have hUB' : eval (a ∘ φ) (upperB4 (polyFn P) j₀) = 0 := by
      obtain ⟨S, hS⟩ := hUB
      rw [← eval_rename, hS, map_mul, haq, zero_mul]
    have hAev := eval_upperA4_of_lowerA4_ne_zero hMA (a ∘ φ) j₀ hslopes
    have hBev := eval_upperB4_of_lowerA4_ne_zero hMA (a ∘ φ) j₀ hslopes
    dsimp only at hAev hBev
    rw [hUA'] at hAev
    rw [hUB'] at hBev
    have hA0 : eval (collapseUpperProf P φ a j₀) (topASub P) = 0 :=
      (mul_eq_zero.mp hAev.symm).resolve_left hprodne
    have hB0 : eval (collapseUpperProf P φ a j₀) (topBSub P) = 0 :=
      (mul_eq_zero.mp hBev.symm).resolve_left hprodne
    rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0, mul_zero, zero_mul, sub_zero]
  by_contra hnd
  have hspec : ∀ z : Fin 5 → K, sweepSpec φ j₀ z (wronskianSub P σ) = 0 := fun z ↦ by
    have hsw := dvd_or_dvd_sweepSpec_of_sweepN_mod hMA φ j₀ k hk_inj hk_ne v hv_not_up hv_tri
      hq hqdeg hvq (rename φ (lowerA4 (polyFn P) i)) (fun _ ↦ 0) (fun _ ↦ 1) (wronskianSub P σ)
      hF_indep hvan z
    have hNC (j : Fin 3) : lowerNC P φ (k j) (v j) 0 1 =
        rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) := by
      rw [lowerNC_eq hMA φ (k j) (v j) (s j) (hv_slot j) 0 1, sub_zero, map_one, one_mul]
    simp only [hNC] at hsw
    exact eq_zero_of_dvd_of_indep hw₂ (hsw.resolve_left hnd)
      (eval_update_sweepSpec_of_not_up φ j₀ z _ w₂ hw₂_up)
  exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA σ
    (eq_zero_of_sweepSpec_eq_zero φ j₀ _ hφ_inj hspec)

/-- `sweepSpec` commutes with a further collapse of the data. -/
theorem rename_sweepSpec [Infinite K] (ψ φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5)
    (z : Fin 5 → K) (F : MvPolynomial NonTop4 K) :
    rename ψ (sweepSpec φ r z F) = sweepSpec (ψ ∘ φ) r z F := by
  refine MvPolynomial.funext fun a ↦ ?_
  rw [eval_rename, eval_sweepSpec, eval_sweepSpec]
  rfl

/-- If `F` vanishes at every profile of upper `r` on a collapse whose direct coordinates factor
through a collapse `c` of `NonTop4`, then `F` vanishes on `c`. -/
theorem rename_eq_zero_of_sweepSpec_eq_zero [Infinite K] (φ : InitialVertex 4 → InitialVertex 4)
    (r : Fin 5) (F : MvPolynomial NonTop4 K) (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (h0 : ∀ z : Fin 5 → K, sweepSpec φ r z F = 0) : rename c F = 0 := by
  classical
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename]
  let S := {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4}
  let emb : S → InitialVertex 4 := fun u ↦ φ ⟨Fin.insertNth r true u.1.1, u.2⟩
  let a : InitialData 4 K := fun w ↦ if hex : ∃ u : S, emb u = w then g (c hex.choose.1) else 0
  have hga : sweepProf φ a r (fun m ↦ g (upSlot r m)) = g ∘ c := by
    funext u; unfold sweepProf; split_ifs with hw
    · have hex : ∃ u' : S, emb u' = emb ⟨u, hw⟩ := ⟨⟨u, hw⟩, rfl⟩
      change a (emb ⟨u, hw⟩) = g (c u)
      simp only [a, hex, dite_true]
      exact congrArg g (hc_fac _ _ hex.choose.2 hw hex.choose_spec)
    · rw [Function.comp_apply, hc_fix u hw]
      exact congrArg g (eq_upSlot_of_not_lt r u hw).1.symm
  rw [← hga, ← eval_sweepSpec, h0, map_zero]

/-! ## 2. The placement `φ₁`: further collapses -/

/-- The embedding of the coordinates of `S₁` at lower `0` of `φ₁`. -/
def iota0 : NonTop4 → InitialVertex 4 := collEmb phi1Collapse5 s1Collapse4 0

theorem iota0_injective : Injective iota0 := collEmb_phi1S_injective 0 (by decide)

/-- Collapse `{1,3}, {1,4} ↦ {1,2}`: upper `1` of `φ₁` goes to `T₀`. -/
def psiT (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 1 3 (by decide) ∨ w = w2Init 1 4 (by decide) then w2Init 1 2 (by decide) else w

/-- Collapse `{1} ↦ {2}` and `{1,2}, {1,3}, {1,4} ↦ {2,3}`: lower `0` of `φ₁` goes to `Σ`. -/
def psiSig (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 1 then w1Init 2
  else if w = w2Init 1 2 (by decide) ∨ w = w2Init 1 3 (by decide) ∨ w = w2Init 1 4 (by decide)
    then w2Init 2 3 (by decide)
  else w

/-- A section of `sigmaCollapse4` on the slots `u₀, w₀₁`. -/
def tauSec (u : NonTop4) : NonTop4 :=
  if u = w1Sub 1 then w1Sub 0
  else if u = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide)
  else u

theorem psiT_iota0_tau : ∀ w : NonTop4, (iota0 w).1 1 = true →
    psiT (iota0 (tauSec (sigmaCollapse4 w))) = psiT (iota0 w) := by decide

theorem psiSig_iota0_sigma : ∀ w : NonTop4,
    psiSig (iota0 (sigmaCollapse4 w)) = psiSig (iota0 w) := by decide

theorem iota0_bit1_of_sigma_moved : ∀ v : NonTop4, sigmaCollapse4 v ≠ v →
    (iota0 v).1 1 = true := by decide

/-- Under `psiSig ∘ φ₁` the lowers `2, 3, 4` lie on `S₁`, with no further identification. -/
theorem psiSig_phi1_lower_s1 : ∀ k : Fin 5, 2 ≤ k.val → ∀ u u' : NonTop4,
    psiSig (phi1Collapse5 (lowerInitSub k u)) = psiSig (phi1Collapse5 (lowerInitSub k u')) →
      s1Collapse4 u = s1Collapse4 u' := by decide

theorem phi1_weight3_unique : ∀ Y : InitialVertex 4, Cube.weight Y.1 = 3 →
    ∀ w : InitialVertex 4, phi1Collapse5 w = Y → w = Y := by decide

theorem phi1_weight3_fixed : ∀ Y : InitialVertex 4, Cube.weight Y.1 = 3 →
    phi1Collapse5 Y = Y := by decide

theorem k234_ge : ∀ j : Fin 3, 2 ≤ ((![2, 3, 4] : Fin 3 → Fin 5) j).val := by decide

theorem s_y1_const : ∀ j : Fin 3,
    (![w3Sub 1, w3Sub 1, w3Sub 1] : Fin 3 → NonTop4) j = w3Sub 1 := by decide

theorem s_y0_const : ∀ j : Fin 3,
    (![w3Sub 0, w3Sub 0, w3Sub 0] : Fin 3 → NonTop4) j = w3Sub 0 := by decide

/-- If `rename e F = 0` and `e` identifies only what the collapse `c` identifies, then `F`
vanishes on `c`. -/
theorem rename_eq_zero_of_rename_eq_zero_of_fac [Infinite K] {τ : Type*}
    {e : NonTop4 → τ} {c : NonTop4 → NonTop4} {F : MvPolynomial NonTop4 K}
    (hfac : ∀ u u' : NonTop4, e u = e u' → c u = c u') (h0 : rename e F = 0) :
    rename c F = 0 := by
  classical
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename]
  let a : τ → K := fun w ↦ if hex : ∃ u : NonTop4, e u = w then g (c hex.choose) else 0
  have hga : a ∘ e = g ∘ c := by
    funext u
    have hex : ∃ u' : NonTop4, e u' = e u := ⟨u, rfl⟩
    simp only [Function.comp_apply, a, hex, dite_true]
    exact congrArg g (hfac _ _ hex.choose_spec)
  rw [← hga, ← eval_rename, h0, map_zero]

/-- `rename φ₁ (lowerA4 0)` is `A` on `S₁` in the coordinates `iota0`. -/
theorem rename_phi1_lower0_eq [Infinite K] (F : MvPolynomial NonTop4 K) :
    rename (phi1Collapse5 ∘ lowerInitSub 0) F = rename iota0 (rename s1Collapse4 F) := by
  rw [rename_rename]
  refine congrArg (fun f ↦ rename f F) (funext fun u ↦ ?_)
  exact phi1_lower_facS 0 (by decide) u

/-- A polynomial in the coordinates of `S₁` that vanishes on `Σ` vanishes, at lower `0` of `φ₁`,
under the collapse `psiSig`. -/
theorem rename_psiSig_iota0_eq_zero {γ : MvPolynomial NonTop4 K}
    (hγ : rename sigmaCollapse4 γ = 0) : rename psiSig (rename iota0 γ) = 0 := by
  rw [rename_rename]
  have hfun : psiSig ∘ iota0 = (psiSig ∘ iota0) ∘ sigmaCollapse4 :=
    funext fun w ↦ (psiSig_iota0_sigma w).symm
  rw [hfun, ← rename_rename, hγ, map_zero]

/-- A divisor of a polynomial on a lower `2, 3, 4` of `φ₁` that vanishes under `psiSig` forces the
polynomial to vanish on `S₁`. -/
theorem rename_s1_eq_zero_of_dvd_lower [Infinite K] {q : MvPolynomial (InitialVertex 4) K}
    (hqsig : rename psiSig q = 0) (k : Fin 5) (hk : 2 ≤ k.val) {F : MvPolynomial NonTop4 K}
    (hdvd : q ∣ rename (phi1Collapse5 ∘ lowerInitSub k) F) : rename s1Collapse4 F = 0 := by
  obtain ⟨R, hR⟩ := hdvd
  have h1 := congrArg (rename psiSig) hR
  rw [map_mul, hqsig, zero_mul, rename_rename] at h1
  exact rename_eq_zero_of_rename_eq_zero_of_fac
    (e := psiSig ∘ (phi1Collapse5 ∘ lowerInitSub k)) (psiSig_phi1_lower_s1 k hk) h1

/-! ## 3. Case (B) -/

set_option maxHeartbeats 1600000 in
/-- **Stratum 5c, case (B).** Let `P` be an `AllDegCandidate` in Stratum 5c with `y₀` alive on
`S₁` and `u₀, w₀₁, w₀₂, w₀₃` dead on `S₁`. Then `(A, B)` on `S₁` has an irreducible common factor
`γ` that vanishes on `Σ` and, placed on lower `0` of `φ₁`, divides `W_{y₁}(P)` on `H₂₃` in the
coordinates of one of the lowers `2, 3, 4`. -/
theorem stratum5c_caseB_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hdead : ∀ v : NonTop4, sigmaCollapse4 v ≠ v →
      rename s1Collapse4 (wronskianSub P v) = 0) :
    ∃ (γ : MvPolynomial NonTop4 K) (v : NonTop4), Irreducible γ ∧ sigmaCollapse4 v ≠ v ∧
      γ.degreeOf v = 1 ∧ γ ∣ rename s1Collapse4 (topASub P) ∧
      γ ∣ rename s1Collapse4 (topBSub P) ∧ rename sigmaCollapse4 γ = 0 ∧
      ∃ j : Fin 3, rename iota0 γ ∣
        rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j)) (wronskianSub P (w3Sub 1)) := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨γ, v, hγ, hmoved, hγdeg, hγA, hγB, hγsig⟩ := exists_sigma_factor h h5c hAS hdead
  refine ⟨γ, v, hγ, hmoved, hγdeg, hγA, hγB, hγsig, ?_⟩
  have hy0 := pairAlive_y0 h
  have hy1 := pairAlive_y1 h
  have hAP := pair_topASub_ne_zero_of_pairAlive hMA (by decide) hy0
  set q : MvPolynomial (InitialVertex 4) K := rename iota0 γ with hqdef
  have hq : Irreducible q := irreducible_rename_of_injective iota0_injective hγ
  have hqdeg : q.degreeOf (iota0 v) = 1 := by
    rw [hqdef, degreeOf_rename_of_injective iota0_injective, hγdeg]
  have hA : q ∣ rename phi1Collapse5 (lowerA4 (polyFn P) 0) := by
    rw [rename_lowerA4_eq hMA, rename_phi1_lower0_eq]
    exact map_dvd (rename iota0) hγA
  have hB : q ∣ rename phi1Collapse5 (lowerB4 (polyFn P) 0) := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename, rename_phi1_lower0_eq]
    exact map_dvd (rename iota0) hγB
  have hq0 := phi1_graph_factor_vars_bit0 h hAS hA
  have hwp : iota0 v ∈ q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, hqdeg]; exact one_ne_zero
  have hwp1 : (iota0 v).1 1 = true := iota0_bit1_of_sigma_moved v hmoved
  have hqsig : rename psiSig q = 0 := rename_psiSig_iota0_eq_zero hγsig
  have hprime : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq
  -- `q` does not divide the slope of lower `1`
  have hqA1 : ¬ q ∣ rename phi1Collapse5 (lowerA4 (polyFn P) 1) := by
    intro hdvd
    have hne : ∀ u : NonTop4, phi1Collapse5 (lowerInitSub 1 u) ≠ iota0 v := fun u heq ↦ by
      have h1 := phi1_lower1_bit1 u
      rw [heq, hwp1] at h1
      exact absurd h1 (by decide)
    refine phi1_lowerA_ne_zero_S hMA hAS 1 (by decide) ?_
    refine eq_zero_of_dvd_of_indep hwp hdvd fun a t ↦ ?_
    rw [rename_lowerA4_eq hMA]
    exact eval_update_rename_lower_of_not_mem phi1Collapse5 1 _ (iota0 v) hne a t
  -- slopes and `W_{y₀}` on lowers `2, 3, 4` are not divisible by `q`
  have hqAk : ∀ k : Fin 5, 2 ≤ k.val → ¬ q ∣ rename phi1Collapse5 (lowerA4 (polyFn P) k) := by
    intro k hk hdvd
    rw [rename_lowerA4_eq hMA] at hdvd
    exact hAS (rename_s1_eq_zero_of_dvd_lower hqsig k hk hdvd)
  have hqW0 : ∀ k : Fin 5, 2 ≤ k.val →
      ¬ q ∣ rename (phi1Collapse5 ∘ lowerInitSub k) (wronskianSub P (w3Sub 0)) := fun k hk hdvd ↦
    hy0S (rename_s1_eq_zero_of_dvd_lower hqsig k hk hdvd)
  -- the sweeping vertices of upper `1` contain the direction `0`
  have hvq1 : ∀ j : Fin 3, (![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
      edgeY5 1 4 (by decide)] : Fin 3 → InitialVertex 4) j ∉ q.vars := by
    intro j hmem
    have hbit := hq0 _ hmem
    have htrue : ∀ j : Fin 3, ((![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide),
        edgeY5 1 4 (by decide)] : Fin 3 → InitialVertex 4) j).1 0 = true := by decide
    rw [htrue j] at hbit
    exact absurd hbit (by decide)
  -- first alternative: the product, or the second alternative
  have hI : q ∣ (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (![2, 3, 4] j))) *
        (∏ j : Fin 3, rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j))
          (wronskianSub P ((![w3Sub 1, w3Sub 1, w3Sub 1] : Fin 3 → NonTop4) j))) ∨
      (q ∣ rename phi1Collapse5 (upperA4 (polyFn P) 0) ∧
        q ∣ rename phi1Collapse5 (upperB4 (polyFn P) 0)) := by
    by_cases hb : ∃ w₁ ∈ q.vars, w₁.1 1 = false
    · obtain ⟨w₁, hw₁, hw₁bit⟩ := hb
      have hup : ∀ (u : NonTop4) (hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
          (phi1Collapse5 ⟨Fin.insertNth (1 : Fin 5) true u.1, hlt⟩).1 1 = true := by decide
      exact dvd_prod_or_dvd_upper_of_graph h phi1Collapse5 (j₀ := 0) (i := 1) (by decide)
        ![2, 3, 4] (by decide) (by decide) (by decide)
        ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
        (by decide) (by decide) ![w3Sub 1, w3Sub 1, w3Sub 1] (by decide) (by decide)
        hq hqdeg hvq1 hA hB hw₁ (fun u hlt heq ↦ by
          have h1 := hup u hlt
          rw [heq, hw₁bit] at h1
          exact absurd h1 (by decide))
    · push Not at hb
      rcases dvd_rename_upperTwoPoint4_or_dvd_upper h phi1Collapse5 hq hqdeg
        (j₀ := 0) (i := 1) (by decide) hA hB 0 1 with hD | hII
      · by_cases hprod : q ∣ (∏ j : Fin 3,
            rename phi1Collapse5 (lowerA4 (polyFn P) (![2, 3, 4] j))) *
            (∏ j : Fin 3, rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j))
              (wronskianSub P ((![w3Sub 1, w3Sub 1, w3Sub 1] : Fin 3 → NonTop4) j)))
        · exact Or.inl hprod
        · exfalso
          -- `q` vanishes when upper `1` is put on `T₀`
          have hqT : rename psiT q = 0 := by
            rw [hqdef, rename_rename]
            refine MvPolynomial.funext fun a ↦ ?_
            rw [eval_rename, map_zero]
            have h1 : eval (a ∘ (psiT ∘ iota0)) γ =
                eval ((a ∘ (psiT ∘ iota0) ∘ tauSec) ∘ sigmaCollapse4) γ := by
              refine eval_congr_vars fun w hw ↦ ?_
              have hwq : iota0 w ∈ q.vars := by
                rw [mem_vars_iff_degreeOf_ne_zero, hqdef,
                  degreeOf_rename_of_injective iota0_injective]
                exact mem_vars_iff_degreeOf_ne_zero.mp hw
              have hbit : (iota0 w).1 1 = true := by
                by_contra hne
                exact hne (by simpa using hb (iota0 w) hwq)
              simp only [Function.comp_apply]
              rw [psiT_iota0_tau w hbit]
            rw [h1, ← eval_rename, hγsig, map_zero]
          have hspecT : ∀ z : Fin 5 → K,
              sweepSpec (psiT ∘ phi1Collapse5) 1 z (wronskianSub P (upSlot 1 0)) = 0 := by
            intro z
            have hd := (dvd_or_dvd_sweepSpec_wronskian_of_dvd_twoPoint h phi1Collapse5
              (j₀ := 0) (i := 1) (by decide) ![2, 3, 4] (by decide) (by decide) (by decide)
              ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
              (by decide) (by decide) ![w3Sub 1, w3Sub 1, w3Sub 1] (by decide)
              hq hqdeg hvq1 hD z).resolve_left hprod
            obtain ⟨R, hR⟩ := hd
            rw [← rename_sweepSpec, hR, map_mul, hqT, zero_mul]
          have hzero := rename_eq_zero_of_sweepSpec_eq_zero (psiT ∘ phi1Collapse5) 1
            (wronskianSub P (upSlot 1 0)) tripleCollapse (by decide) (by decide) hspecT
          exact tripleAlive_y0 h hzero
      · exact Or.inr hII
  -- every outcome but `q ∣ W_{y₁}` at a lower `2, 3, 4` is impossible
  have hfinish : q ∣ (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (![2, 3, 4] j))) *
        (∏ j : Fin 3, rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j))
          (wronskianSub P ((![w3Sub 1, w3Sub 1, w3Sub 1] : Fin 3 → NonTop4) j))) →
      ∃ j : Fin 3, q ∣ rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j))
        (wronskianSub P (w3Sub 1)) := by
    intro hprod
    rcases hprime.dvd_or_dvd hprod with h1 | h2
    · exfalso
      obtain ⟨j, -, hj⟩ := hprime.exists_mem_finset_dvd h1
      exact hqAk _ (k234_ge j) hj
    · obtain ⟨j, -, hj⟩ := hprime.exists_mem_finset_dvd h2
      rw [s_y1_const j] at hj
      exact ⟨j, hj⟩
  rcases hI with hprod | hII
  · exact hfinish hprod
  · exfalso
    -- second alternative
    have hAkP : ∀ k : Fin 5, 2 ≤ k.val → rename phi1Collapse5 (lowerA4 (polyFn P) k) ≠ 0 :=
      fun k hk ↦ phi1_lowerA_ne_zero_P hMA hAP k hk
    have hA1ne : rename phi1Collapse5 (lowerA4 (polyFn P) 1) ≠ 0 :=
      phi1_lowerA_ne_zero_S hMA hAS 1 (by decide)
    have hW0P : ∀ k : Fin 5, 2 ≤ k.val →
        rename (phi1Collapse5 ∘ lowerInitSub k) (wronskianSub P (w3Sub 0)) ≠ 0 :=
      fun k hk ↦ phi1_lowerW_ne_zero_P k hk _ hy0
    have hW0S : rename (phi1Collapse5 ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 :=
      lower_rename_ne_zero_of_fac (phi1_lower_facS 1 (by decide))
        (collEmb_phi1S_injective 1 (by decide)) hy0S
    have hdegle : ∀ Y : InitialVertex 4, Cube.weight Y.1 = 3 → Y ∈ q.vars → q.degreeOf Y = 1 := by
      intro Y hY3 hYq
      have hne : q.degreeOf Y ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hYq
      have hle : (rename phi1Collapse5 (lowerA4 (polyFn P) 0)).degreeOf Y ≤ 1 := by
        have huniq : ∀ w : InitialVertex 4, phi1Collapse5 w = Y → w = Y :=
          phi1_weight3_unique Y hY3
        have hYfix : phi1Collapse5 Y = Y := phi1_weight3_fixed Y hY3
        have h1 := degreeOf_rename_le_of_unique_preimage phi1Collapse5
          (lowerA4 (polyFn P) 0) Y (fun x hx ↦ huniq x (hx.trans hYfix))
        rw [hYfix] at h1
        refine h1.trans ?_
        rw [lowerA4_eq_rename_topASub hMA]
        by_cases hex : ∃ u : NonTop4, lowerInitSub 0 u = Y
        · obtain ⟨u, rfl⟩ := hex
          rw [degreeOf_rename_of_injective (lowerInitSub_injective 0)]
          exact degreeOf_restrictNonTop_le
            (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
        · have h0 : (rename (lowerInitSub 0) (topASub P)).degreeOf Y = 0 := by
            by_contra hne0
            have hmem := mem_vars_iff_degreeOf_ne_zero.mpr hne0
            have hsub := vars_rename (lowerInitSub 0) (topASub P) hmem
            obtain ⟨u, -, hu⟩ := Finset.mem_image.mp hsub
            exact hex ⟨u, hu⟩
          omega
      obtain ⟨R, hR⟩ := hA
      have hAne : rename phi1Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 :=
        phi1_lowerA_ne_zero_S hMA hAS 0 (by decide)
      have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hAne)
      have hdeg := degreeOf_mul_eq hq.ne_zero hR0 (n := Y)
      rw [← hR] at hdeg
      omega
    by_cases h2 : edgeY5 0 2 (by decide) ∈ q.vars
    · refine false_of_dvd_upper_of_graph h phi1Collapse5 (j₀ := 0) (i := 2) (by decide)
        ![1, 3, 4] (by decide) (by decide) (by decide)
        ![edgeY5 0 1 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
        (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (by decide)
        (edgeY5 0 2 (by decide)) (w3Sub 0) (by decide) (by decide) (by decide)
        hq (hdegle _ (by decide) h2) hII.1 hII.2 (hqAk 2 (by decide)) (fun j ↦ ?_) (fun j ↦ ?_)
      · fin_cases j
        · exact hA1ne
        · exact hAkP 3 (by decide)
        · exact hAkP 4 (by decide)
      · fin_cases j
        · exact hW0S
        · exact hW0P 3 (by decide)
        · exact hW0P 4 (by decide)
    · by_cases h3 : edgeY5 0 3 (by decide) ∈ q.vars
      · refine false_of_dvd_upper_of_graph h phi1Collapse5 (j₀ := 0) (i := 3) (by decide)
          ![1, 2, 4] (by decide) (by decide) (by decide)
          ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 4 (by decide)]
          (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (by decide)
          (edgeY5 0 3 (by decide)) (w3Sub 0) (by decide) (by decide) (by decide)
          hq (hdegle _ (by decide) h3) hII.1 hII.2 (hqAk 3 (by decide)) (fun j ↦ ?_) (fun j ↦ ?_)
        · fin_cases j
          · exact hA1ne
          · exact hAkP 2 (by decide)
          · exact hAkP 4 (by decide)
        · fin_cases j
          · exact hW0S
          · exact hW0P 2 (by decide)
          · exact hW0P 4 (by decide)
      · by_cases h4 : edgeY5 0 4 (by decide) ∈ q.vars
        · refine false_of_dvd_upper_of_graph h phi1Collapse5 (j₀ := 0) (i := 4) (by decide)
            ![1, 2, 3] (by decide) (by decide) (by decide)
            ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
            (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (by decide)
            (edgeY5 0 4 (by decide)) (w3Sub 0) (by decide) (by decide) (by decide)
            hq (hdegle _ (by decide) h4) hII.1 hII.2 (hqAk 4 (by decide)) (fun j ↦ ?_)
            (fun j ↦ ?_)
          · fin_cases j
            · exact hA1ne
            · exact hAkP 2 (by decide)
            · exact hAkP 3 (by decide)
          · fin_cases j
            · exact hW0S
            · exact hW0P 2 (by decide)
            · exact hW0P 3 (by decide)
        · -- no `y₁, y₂, y₃` in `q`: sweep lowers `2, 3, 4` modulo `q`
          have hvq0 : ∀ j : Fin 3, (![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide),
              edgeY5 0 4 (by decide)] : Fin 3 → InitialVertex 4) j ∉ q.vars := by
            intro j; fin_cases j
            · exact h2
            · exact h3
            · exact h4
          have hup0 : ∀ (u : NonTop4)
              (hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
              (phi1Collapse5 ⟨Fin.insertNth (0 : Fin 5) true u.1, hlt⟩).1 0 = true := by decide
          have hsw := dvd_prod_of_dvd_upper_sweep h phi1Collapse5 (j₀ := 0) (i := 1) (by decide)
            ![2, 3, 4] (by decide) (by decide) (by decide)
            ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
            (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (by decide)
            hq hqdeg hvq0 hII.1 hII.2 hwp (fun u hlt heq ↦ by
              have h1 := hup0 u hlt
              rw [heq, hq0 _ hwp] at h1
              exact absurd h1 (by decide))
          rcases hprime.dvd_or_dvd hsw with h1 | h2'
          · rcases hprime.dvd_or_dvd h1 with h1a | h1b
            · exact hqA1 h1a
            · obtain ⟨j, -, hj⟩ := hprime.exists_mem_finset_dvd h1b
              exact hqAk _ (k234_ge j) hj
          · obtain ⟨j, -, hj⟩ := hprime.exists_mem_finset_dvd h2'
            rw [s_y0_const j] at hj
            exact hqW0 _ (k234_ge j) hj

end LeafBetaCaseB

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
