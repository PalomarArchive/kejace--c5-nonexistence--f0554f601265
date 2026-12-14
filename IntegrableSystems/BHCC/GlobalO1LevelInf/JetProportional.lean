module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.TripleDeadY0Zero
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Empty

/-!
# Theorem F.1 of lane L8y: proportional first jets along `T₀` (`JetProportional`)

Dossier `docs/conjectures/o1-level-inf-l8y.md`, §§2b, 2d. Let `P` be an `AllDegCandidate` with
`P ≡ 0` on `T₀` (`TripleZero P`). Then `[M₂, M₃] ≡ 0` on `T₀`
(`rename tripleCollapse (jetBracket P) = 0`).

Proof, without `ε`-expansions:

* Placement `F'` (`a₀₃ ↦ a₀₂`) with `a₀₄ = a₀₂ + δ`: upper `0` lies on `{u₁ = u₂}`, and since `P ≡ 0`
  on `T₀`, `(A, B)` at its profile equals `δ · (∂_{u₃}A, ∂_{u₃}B)`. The cross identity of uppers
  `0, 1` gives `E(δ) := [∂_{u₃}(A, B)(upper 0), (A, B)(upper 1)] = 0` for all good `δ ≠ 0`. `E` is a
  rational function of `δ` regular at `0` (`RegAt0`), so `E(0) = 0`. At `δ = 0` the data is placement
  `F` (`a₀₂ = a₀₃ = a₀₄`). The same with `F''` (`a₀₄ ↦ a₀₂`, `a₀₃ = a₀₂ + δ`) gives the `u₂`-jet.
  So `M₂` and `M₃` are both proportional to `(A, B)` at the profile of upper `1`, hence to each other
  wherever upper `1` is nondegenerate.
* The profiles of upper `0` under `F` sweep `T₀` (`rename_eq_zero_of_sweep4_collapse_open`, a
  four-lower sweep on a collapse for test polynomials of any degree, with an open condition), by the
  same vertices as in `hypTripleDeadY0Zero`.

Result: `tripleZero_jetBracket : TripleZero P → rename tripleCollapse (jetBracket P) = 0` for every
`AllDegCandidate P`, and `gapRegimeI1 : GapRegimeI1 K`.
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

section JetProportional

variable {K : Type*} [Field K]

/-! ## 1. Functions regular at `0` -/

/-- `φ` agrees with a quotient of polynomials `p / q` with `q(0) ≠ 0`, wherever `q ≠ 0`. -/
def RegAt0 (φ : K → K) : Prop :=
  ∃ p q : Polynomial K, q.eval 0 ≠ 0 ∧ ∀ δ, q.eval δ ≠ 0 → φ δ * q.eval δ = p.eval δ

theorem regAt0_poly (p : Polynomial K) : RegAt0 (fun δ ↦ p.eval δ) :=
  ⟨p, 1, by simp, fun δ _ ↦ by simp⟩

theorem regAt0_const (c : K) : RegAt0 (fun _ : K ↦ c) := by
  simpa using regAt0_poly (K := K) (Polynomial.C c)

theorem RegAt0.add {φ ψ : K → K} (h1 : RegAt0 φ) (h2 : RegAt0 ψ) : RegAt0 (fun δ ↦ φ δ + ψ δ) := by
  obtain ⟨p1, q1, hq1, h1⟩ := h1
  obtain ⟨p2, q2, hq2, h2⟩ := h2
  refine ⟨p1 * q2 + p2 * q1, q1 * q2, by simp [hq1, hq2], fun δ hδ ↦ ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add] at hδ ⊢
  have e1 := h1 δ (left_ne_zero_of_mul hδ)
  have e2 := h2 δ (right_ne_zero_of_mul hδ)
  rw [← e1, ← e2]; ring

theorem RegAt0.mul {φ ψ : K → K} (h1 : RegAt0 φ) (h2 : RegAt0 ψ) : RegAt0 (fun δ ↦ φ δ * ψ δ) := by
  obtain ⟨p1, q1, hq1, h1⟩ := h1
  obtain ⟨p2, q2, hq2, h2⟩ := h2
  refine ⟨p1 * p2, q1 * q2, by simp [hq1, hq2], fun δ hδ ↦ ?_⟩
  simp only [Polynomial.eval_mul] at hδ ⊢
  have e1 := h1 δ (left_ne_zero_of_mul hδ)
  have e2 := h2 δ (right_ne_zero_of_mul hδ)
  rw [← e1, ← e2]; ring

theorem regAt0_div (p q : Polynomial K) (hq : q.eval 0 ≠ 0) :
    RegAt0 (fun δ ↦ p.eval δ / q.eval δ) :=
  ⟨p, q, hq, fun δ hδ ↦ div_mul_cancel₀ _ hδ⟩

/-- A regular function vanishing at infinitely many points vanishes at `0`. -/
theorem RegAt0.eq_zero_at_zero [Infinite K] {φ : K → K} (h : RegAt0 φ)
    (hinf : {δ : K | φ δ = 0}.Infinite) : φ 0 = 0 := by
  classical
  obtain ⟨p, q, hq0, hpq⟩ := h
  have hqne : q ≠ 0 := fun h0 ↦ hq0 (by rw [h0, Polynomial.eval_zero])
  have hfin : (q.roots.toFinset : Set K).Finite := Finset.finite_toSet _
  have hp : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p ((hinf.diff hfin).mono fun δ hδ ↦ ?_)
    obtain ⟨hδ0, hδq⟩ := hδ
    have hqδ : q.eval δ ≠ 0 := fun h0 ↦ hδq (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hqne).mpr h0)))
    show p.eval δ = 0
    rw [← hpq δ hqδ, show φ δ = 0 from hδ0, zero_mul]
  have h0 := hpq 0 hq0
  rw [hp, Polynomial.eval_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_right hq0

/-- Evaluation of any polynomial at a point whose coordinates are regular is regular. -/
theorem regAt0_eval {σ : Type*} (g : K → σ → K) (hg : ∀ v, RegAt0 (fun δ ↦ g δ v))
    (R : MvPolynomial σ K) : RegAt0 (fun δ ↦ eval (g δ) R) := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using regAt0_const c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p v hp => simpa only [map_mul, eval_X] using hp.mul (hg v)

/-! ## 2. Four-lower sweep on a collapse, any degree, with an open condition -/

/-- **Four-lower sweep on a collapse (general test polynomial).** -/
theorem rename_eq_zero_of_sweep4_collapse_open [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k₄ : Fin 5) (hk₄r : k₄ ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne₄ : ∀ i : Fin 3, k i ≠ k₄)
    (hcover : ∀ m : Fin 5, m ≠ r → m ≠ k₄ → ∃ i, k i = m)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v) (v₄ : InitialVertex 4)
    (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv₄_not_up : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v₄)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (hv₄_low : ∀ (i : Fin 3) (u : NonTop4), φ (lowerInitSub (k i) u) ≠ v₄)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (s₄ : NonTop4) (hv₄_slot : ∀ u : NonTop4, φ (lowerInitSub k₄ u) = v₄ ↔ u = s₄)
    (hA : ∀ m : Fin 5, rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (hW₄ : rename (φ ∘ lowerInitSub k₄) (wronskianSub P s₄) ≠ 0)
    (Gopen : MvPolynomial (InitialVertex 4) K) (hGo : Gopen ≠ 0)
    (F : MvPolynomial NonTop4 K)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    rename c F = 0 := by
  classical
  have hMA := h.multiAffine
  set σ : NonTop4 := upSlot r k₄ with hσ
  let Gx (x : K) : MvPolynomial NonTop4 K :=
    aeval (fun u ↦ if u = σ then C x else (X u : MvPolynomial NonTop4 K)) F
  have hGx_ev (x : K) (g : NonTop4 → K) : eval g (Gx x) = eval (update g σ x) F := by
    simp only [Gx]; rw [eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f F) (funext fun u ↦ ?_)
    by_cases hu : u = σ
    · subst hu; simp
    · simp [hu]
  have hGx_ind (x : K) (g : NonTop4 → K) (y : K) : eval (update g σ y) (Gx x) = eval g (Gx x) := by
    rw [hGx_ev, hGx_ev, update_idem]
  let Gs : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      rename (φ ∘ lowerInitSub k₄) (wronskianSub P s₄) * Gopen
  have hGs : Gs ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA m) hW₄) hGo
  have hsplit (b : InitialData 4 K) (hb : eval b Gs ≠ 0) :
      (∀ m : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) ∧
        eval (b ∘ φ ∘ lowerInitSub k₄) (wronskianSub P s₄) ≠ 0 ∧ eval b Gopen ≠ 0 := by
    dsimp only [Gs] at hb
    rw [map_mul, map_mul, map_prod] at hb
    have h12 := (mul_ne_zero_iff.mp hb).1
    refine ⟨fun m ↦ ?_, ?_, (mul_ne_zero_iff.mp hb).2⟩
    · have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h12).1) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    · have h1 := (mul_ne_zero_iff.mp h12).2
      rwa [eval_rename] at h1
  -- at a good point, `F` vanishes at the profile with any value in the slot `σ`
  have hparts (a : InitialData 4 K) (ha : eval a Gs ≠ 0) (x : K) :
      eval (update (collapseUpperProf P φ a r) σ x) F = 0 := by
    obtain ⟨hlow, hWa, -⟩ := hsplit a ha
    set p := collapseUpperProf P φ a r with hp
    set T : Set K := {t : K | eval (update a v₄ t) Gs = 0}ᶜ with hT
    have hTinf : T.Infinite := (finite_bad_line Gs a v₄ ha).infinite_compl
    have hprof (t : K) : collapseUpperProf P φ (update a v₄ t) r =
        update p σ (lowerZ P φ (update a v₄ t) k₄) := by
      have hZ : lowerZ P φ (update a v₄ t) =
          update (update (lowerZ P φ a) r (lowerZ P φ (update a v₄ t) r)) k₄
            (lowerZ P φ (update a v₄ t) k₄) := by
        funext m
        by_cases hm : m = k₄
        · subst hm; rw [update_self]
        · rw [update_of_ne hm]
          by_cases hmr : m = r
          · subst hmr; rw [update_self]
          · rw [update_of_ne hmr]
            obtain ⟨i, rfl⟩ := hcover m hmr hm
            exact lowerZ_update_of_not_mem hMA φ a (k i) v₄ t (hv₄_low i)
      rw [collapseUpperProf_eq_sweepProf, hZ, sweepProf_update_data_of_not_up φ a r _ v₄ t
        hv₄_not_up, sweepProf_update φ a r _ hk₄r, sweepProf_update_self, hp,
        collapseUpperProf_eq_sweepProf, update_self]
    have hinj : Set.InjOn (fun t : K ↦ lowerZ P φ (update a v₄ t) k₄) T := by
      intro t ht t' ht' heq
      exact lowerZ_update_inj hMA φ a k₄ v₄ s₄ hv₄_slot hWa ((hsplit _ ht).1 k₄)
        ((hsplit _ ht').1 k₄) heq
    have hQ0 : uniSlice σ p F = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY
      show (uniSlice σ p F).eval _ = 0
      rw [uniSlice_eval, ← hprof]
      obtain ⟨hl, -, hg⟩ := hsplit _ ht
      exact hvan _ hg hl
    have := congrArg (Polynomial.eval x) hQ0
    rwa [Polynomial.eval_zero, uniSlice_eval] at this
  -- a base point for the skip sweep
  have hP3 : Gs * ∏ j : Fin 3, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 :=
    mul_ne_zero hGs (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j)
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP3
  rw [map_mul, map_prod] at ha₀
  have ha₀G : eval a₀ Gs ≠ 0 := (mul_ne_zero_iff.mp ha₀).1
  have ha₀low := (hsplit a₀ ha₀G).1
  have hnc (j : Fin 3) := exists_nc_of_wronskian_at_slot hMA φ (k j) (v j) (s j) (hv_slot j) a₀
    (by
      have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) j (Finset.mem_univ j)
      rwa [eval_rename] at h1)
  have hskip (x : K) : rename c (Gx x) = 0 :=
    rename_eq_zero_of_triangular_sweep_skip1_collapse hMA φ r k₄ hk₄r k hk_inj hk_ne_r hk_ne₄ v
      hv_inj c hc_fac hc_fix hv_not_up hv_tri Gs a₀ ha₀G (fun m _ _ ↦ ha₀low m) hnc (Gx x)
      (hGx_ind x) (fun a ha _ ↦ by rw [hGx_ev]; exact hparts a ha x)
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename]
  have h1 := congrArg (MvPolynomial.eval g) (hskip ((g ∘ c) σ))
  rw [eval_rename, map_zero, hGx_ev, update_eq_self] at h1
  exact h1

/-! ## 3. The jet relation from a one-step perturbation of placement `F` -/

theorem collapseUpperProf_congr {P : MvPolynomial (Vertex 4) K}
    {φ φ' : InitialVertex 4 → InitialVertex 4} {a a' : InitialData 4 K} (h : a ∘ φ = a' ∘ φ')
    (r : Fin 5) : collapseUpperProf P φ a r = collapseUpperProf P φ' a' r := by
  funext v; unfold collapseUpperProf; split_ifs
  · exact congrFun h _
  · rw [h]

theorem eval_update_comp_eq_uniSlice (b : InitialData 4 K) (e : InitialVertex 4)
    (ψ : InitialVertex 4 → InitialVertex 4) (R : MvPolynomial (InitialVertex 4) K) (t : K) :
    eval (update b e t ∘ ψ) R = (uniSlice e b (rename ψ R)).eval t := by
  classical
  rw [uniSlice_eval, eval_rename]

/-- **Jet relation.** If `P ≡ 0` on `T₀`, the `u_s`-jet of `(A, B)` at the profile of upper `0`
under placement `F` is proportional to `(A, B)` at the profile of upper `1`. Here `ψ` is placement
`F` with the vertex `e` released, `s` its slot in upper `0`. -/
theorem jet_rel [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hT : TripleZero P) (ψ φF : InitialVertex 4 → InitialVertex 4) (e e2 : InitialVertex 4)
    (he : e ≠ e2) (s : NonTop4)
    (hcomp : ∀ a : InitialData 4 K, update a e (a e2) ∘ ψ = a ∘ φF)
    (hs_lt : Cube.weight (Fin.insertNth (0 : Fin 5) true s.1) < 4)
    (hs_iff : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      ψ ⟨Fin.insertNth 0 true u.1, hw⟩ = e ↔ u = s)
    (hT0 : ∀ d : InitialData 4 K, update (collapseUpperProf P ψ d 0) s (d e2) ∘ tripleCollapse =
      update (collapseUpperProf P ψ d 0) s (d e2))
    (a : InitialData 4 K) (hlow : ∀ k : Fin 5, eval (a ∘ φF) (lowerA4 (polyFn P) k) ≠ 0) :
    eval (collapseUpperProf P φF a 0) (pderiv s (topASub P)) *
        eval (collapseUpperProf P φF a 1) (topBSub P) -
      eval (collapseUpperProf P φF a 0) (pderiv s (topBSub P)) *
        eval (collapseUpperProf P φF a 1) (topASub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  set c := a e2 with hc
  set b := update a e c with hb
  have hbe : b e = c := by rw [hb, update_self]
  have hbe2 : b e2 = c := by rw [hb, update_of_ne he.symm]
  have hbψ : b ∘ ψ = a ∘ φF := hcomp a
  have hbb (t : K) : update b e t = update a e t := by rw [hb, update_idem]
  have hlowb : ∀ k : Fin 5, eval (b ∘ ψ) (lowerA4 (polyFn P) k) ≠ 0 := by rw [hbψ]; exact hlow
  let E (t : K) : K :=
    eval (collapseUpperProf P ψ (update b e t) 0) (pderiv s (topASub P)) *
        eval (collapseUpperProf P ψ (update b e t) 1) (topBSub P) -
      eval (collapseUpperProf P ψ (update b e t) 0) (pderiv s (topBSub P)) *
        eval (collapseUpperProf P ψ (update b e t) 1) (topASub P)
  -- regularity
  have hcoord (r : Fin 5) (v : NonTop4) :
      RegAt0 (fun δ ↦ collapseUpperProf P ψ (update b e (c + δ)) r v) := by
    unfold collapseUpperProf
    by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
    · simp only [hw, dite_true]
      by_cases hve : ψ ⟨Fin.insertNth r true v.1, hw⟩ = e
      · simp only [hve, update_self]
        have := regAt0_poly (K := K) (Polynomial.C c + Polynomial.X)
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] at this
        exact this
      · simp only [update_of_ne hve]; exact regAt0_const _
    · simp only [hw, dite_false]
      set m := missCoord (Fin.insertNth r true v.1)
      have hq : ((uniSlice e b (rename ψ (lowerA4 (polyFn P) m))).comp
          (Polynomial.C c + Polynomial.X)).eval 0 ≠ 0 := by
        rw [Polynomial.eval_comp]; simp only [Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_X, add_zero]
        rw [← eval_update_comp_eq_uniSlice, ← hbe, update_eq_self]; exact hlowb m
      convert regAt0_div (-((uniSlice e b (rename ψ (lowerB4 (polyFn P) m))).comp
        (Polynomial.C c + Polynomial.X))) _ hq using 2 with δ
      rw [eval_update_comp_eq_uniSlice, eval_update_comp_eq_uniSlice]
      simp [Polynomial.eval_comp, neg_div]
  have hreg : RegAt0 (fun δ ↦ E (c + δ)) := by
    have hg (r : Fin 5) (R : MvPolynomial NonTop4 K) :
        RegAt0 (fun δ ↦ eval (collapseUpperProf P ψ (update b e (c + δ)) r) R) :=
      regAt0_eval (fun δ ↦ collapseUpperProf P ψ (update b e (c + δ)) r) (hcoord r) R
    have h1 := ((hg 0 (pderiv s (topASub P))).mul (hg 1 (topBSub P))).add
      (((regAt0_const (-1 : K)).mul (hg 0 (pderiv s (topBSub P)))).mul (hg 1 (topASub P)))
    convert h1 using 2 with δ
    simp only [E]; ring
  -- vanishing at good `t ≠ c`
  set T : Set K := {t : K | ∃ k : Fin 5,
    eval (update b e t ∘ ψ) (lowerA4 (polyFn P) k) = 0}ᶜ with hT'
  have hTinf : T.Infinite := (finite_bad_update (P := P) ψ b e hlowb).infinite_compl
  have hvanE (t : K) (ht : t ∈ T) (htc : t ≠ c) : E t = 0 := by
    have hlowt (k : Fin 5) : eval (update b e t ∘ ψ) (lowerA4 (polyFn P) k) ≠ 0 :=
      fun h0 ↦ ht ⟨k, h0⟩
    have hcr := cross_at h ψ 0 1 (update b e t) hlowt
    set p0 := collapseUpperProf P ψ (update b e t) 0 with hp0
    set p1 := collapseUpperProf P ψ (update b e t) 1 with hp1
    have hp0s : p0 s = t := by
      rw [hp0]; unfold collapseUpperProf
      rw [dif_pos hs_lt, (hs_iff s hs_lt).mpr rfl, update_self]
    have hde2 : (update b e t) e2 = c := by rw [update_of_ne he.symm, hbe2]
    have hq := hT0 (update b e t)
    rw [hde2, ← hp0] at hq
    have hA0 : eval (update p0 s c) (topASub P) = 0 := by
      rw [← hq, ← eval_rename, hT.1, map_zero]
    have hB0 : eval (update p0 s c) (topBSub P) = 0 := by
      rw [← hq, ← eval_rename, hT.2, map_zero]
    have eA := eval_update_of_degreeOf_le_one (hAdeg s) p0 c
    have eB := eval_update_of_degreeOf_le_one (hBdeg s) p0 c
    have fA := eval_update_of_degreeOf_le_one (hAdeg s) p0 (p0 s)
    have fB := eval_update_of_degreeOf_le_one (hBdeg s) p0 (p0 s)
    rw [update_eq_self, hp0s] at fA fB
    have key : (t - c) * E t = 0 := by
      simp only [E]
      rw [← hp0, ← hp1]
      linear_combination hcr - eval p1 (topBSub P) * fA + eval p1 (topASub P) * fB
        + eval p1 (topBSub P) * eA - eval p1 (topASub P) * eB
        - eval p1 (topBSub P) * hA0 + eval p1 (topASub P) * hB0
    exact (mul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr htc)
  have hinf : {δ : K | E (c + δ) = 0}.Infinite := by
    have h1 : ((fun t ↦ t - c) '' (T \ {c})).Infinite :=
      (hTinf.diff (Set.finite_singleton c)).image fun x _ y _ hxy ↦ by simpa using hxy
    refine h1.mono fun δ hδ ↦ ?_
    obtain ⟨t, ⟨ht, htc⟩, rfl⟩ := hδ
    show E (c + (t - c)) = 0
    rw [add_sub_cancel]; exact hvanE t ht htc
  have hE0 := hreg.eq_zero_at_zero hinf
  simp only [add_zero] at hE0
  have hc0 : update b e c = b := by rw [← hbe, update_eq_self]
  have hpr (r : Fin 5) : collapseUpperProf P ψ (update b e c) r = collapseUpperProf P φF a r := by
    rw [hc0]; exact collapseUpperProf_congr hbψ r
  simp only [E, hpr] at hE0
  exact hE0

/-! ## 4. Placements `F'` and `F''` -/

/-- `Q₅` collapse `a₀₃ ↦ a₀₂` (placement `F` with `a₀₄` released). -/
def f3Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 3 (by decide) then w2Init 0 2 (by decide) else w

/-- `Q₅` collapse `a₀₄ ↦ a₀₂` (placement `F` with `a₀₃` released). -/
def f2Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w2Init 0 4 (by decide) then w2Init 0 2 (by decide) else w

theorem f3_cases : ∀ w : InitialVertex 4,
    (f3Collapse5 w = w2Init 0 4 (by decide) ∧ fCollapse5 w = w2Init 0 2 (by decide)) ∨
      (f3Collapse5 w ≠ w2Init 0 4 (by decide) ∧ f3Collapse5 w = fCollapse5 w) := by decide

theorem f2_cases : ∀ w : InitialVertex 4,
    (f2Collapse5 w = w2Init 0 3 (by decide) ∧ fCollapse5 w = w2Init 0 2 (by decide)) ∨
      (f2Collapse5 w ≠ w2Init 0 3 (by decide) ∧ f2Collapse5 w = fCollapse5 w) := by decide

theorem f3_comp (a : InitialData 4 K) :
    update a (w2Init 0 4 (by decide)) (a (w2Init 0 2 (by decide))) ∘ f3Collapse5 =
      a ∘ fCollapse5 := by
  funext w
  rcases f3_cases w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [comp_apply, comp_apply, h1, h2, update_self]
  · rw [comp_apply, comp_apply, update_of_ne h1, h2]

theorem f2_comp (a : InitialData 4 K) :
    update a (w2Init 0 3 (by decide)) (a (w2Init 0 2 (by decide))) ∘ f2Collapse5 =
      a ∘ fCollapse5 := by
  funext w
  rcases f2_cases w with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [comp_apply, comp_apply, h1, h2, update_self]
  · rw [comp_apply, comp_apply, update_of_ne h1, h2]

private theorem tc_cases (v : NonTop4) :
    tripleCollapse v = v ∨
      (tripleCollapse v = w1Sub 1 ∧ (v = w1Sub 1 ∨ v = w1Sub 2 ∨ v = w1Sub 3)) := by
  revert v; decide

theorem f3_upper0_u : ∀ u : NonTop4, (u = w1Sub 1 ∨ u = w1Sub 2) →
    ∃ hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4,
      f3Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ = w2Init 0 2 (by decide) := by decide

theorem f2_upper0_u : ∀ u : NonTop4, (u = w1Sub 1 ∨ u = w1Sub 3) →
    ∃ hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4,
      f2Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ = w2Init 0 2 (by decide) := by decide

theorem f3_T0 {P : MvPolynomial (Vertex 4) K} (d : InitialData 4 K) :
    update (collapseUpperProf P f3Collapse5 d 0) (w1Sub 3) (d (w2Init 0 2 (by decide))) ∘
        tripleCollapse =
      update (collapseUpperProf P f3Collapse5 d 0) (w1Sub 3) (d (w2Init 0 2 (by decide))) := by
  have hval (u : NonTop4) (hu : u = w1Sub 1 ∨ u = w1Sub 2 ∨ u = w1Sub 3) :
      update (collapseUpperProf P f3Collapse5 d 0) (w1Sub 3) (d (w2Init 0 2 (by decide))) u =
        d (w2Init 0 2 (by decide)) := by
    by_cases h3 : u = w1Sub 3
    · rw [h3, update_self]
    · rw [update_of_ne h3]
      obtain ⟨hw, he⟩ := f3_upper0_u u (by tauto)
      unfold collapseUpperProf; rw [dif_pos hw, he]
  funext v
  rcases tc_cases v with h1 | ⟨h1, hv⟩
  · rw [comp_apply, h1]
  · rw [comp_apply, h1, hval _ (Or.inl rfl), hval v hv]

theorem f2_T0 {P : MvPolynomial (Vertex 4) K} (d : InitialData 4 K) :
    update (collapseUpperProf P f2Collapse5 d 0) (w1Sub 2) (d (w2Init 0 2 (by decide))) ∘
        tripleCollapse =
      update (collapseUpperProf P f2Collapse5 d 0) (w1Sub 2) (d (w2Init 0 2 (by decide))) := by
  have hval (u : NonTop4) (hu : u = w1Sub 1 ∨ u = w1Sub 2 ∨ u = w1Sub 3) :
      update (collapseUpperProf P f2Collapse5 d 0) (w1Sub 2) (d (w2Init 0 2 (by decide))) u =
        d (w2Init 0 2 (by decide)) := by
    by_cases h2 : u = w1Sub 2
    · rw [h2, update_self]
    · rw [update_of_ne h2]
      obtain ⟨hw, he⟩ := f2_upper0_u u (by tauto)
      unfold collapseUpperProf; rw [dif_pos hw, he]
  funext v
  rcases tc_cases v with h1 | ⟨h1, hv⟩
  · rw [comp_apply, h1]
  · rw [comp_apply, h1, hval _ (Or.inl rfl), hval v hv]

/-! ## 5. Theorem F.1 and the emptiness of Regime `I₁` -/

/-- **Theorem F.1 (kernel-checked).** If `P ≡ 0` on `T₀`, the first jets `M₂, M₃` are proportional
on `T₀`. -/
theorem tripleZero_jetBracket [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hT : TripleZero P) : rename tripleCollapse (jetBracket P) = 0 := by
  have hMA := h.multiAffine
  have hvan (a : InitialData 4 K) (hGa : eval a (clearedUpperW P fCollapse5 1 bSub) ≠ 0)
      (hlow : ∀ m : Fin 5, eval (a ∘ fCollapse5) (lowerA4 (polyFn P) m) ≠ 0) :
      eval (collapseUpperProf P fCollapse5 a 0) (jetBracket P) = 0 := by
    have r3 := jet_rel h hT f3Collapse5 fCollapse5 (w2Init 0 4 (by decide))
      (w2Init 0 2 (by decide)) (by decide) (w1Sub 3) f3_comp (by decide) (by decide) f3_T0 a hlow
    have r2 := jet_rel h hT f2Collapse5 fCollapse5 (w2Init 0 3 (by decide))
      (w2Init 0 2 (by decide)) (by decide) (w1Sub 2) f2_comp (by decide) (by decide) f2_T0 a hlow
    rw [eval_clearedUpperW hMA fCollapse5 1 bSub a (fun m _ ↦ hlow m)] at hGa
    have hW1 := right_ne_zero_of_mul hGa
    have hAB : eval (collapseUpperProf P fCollapse5 a 1) (topASub P) ≠ 0 ∨
        eval (collapseUpperProf P fCollapse5 a 1) (topBSub P) ≠ 0 := by
      by_contra hc; push Not at hc
      apply hW1; rw [wronskianSub, map_sub, map_mul, map_mul, hc.1, hc.2]; ring
    simp only [jetBracket, map_sub, map_mul]
    rcases hAB with hA1 | hB1
    · refine mul_left_cancel₀ hA1 ?_
      linear_combination eval (collapseUpperProf P fCollapse5 a 0) (pderiv (w1Sub 3) (topASub P)) * r2
        - eval (collapseUpperProf P fCollapse5 a 0) (pderiv (w1Sub 2) (topASub P)) * r3
    · refine mul_left_cancel₀ hB1 ?_
      linear_combination
        eval (collapseUpperProf P fCollapse5 a 0) (pderiv (w1Sub 3) (topBSub P)) * r2
        - eval (collapseUpperProf P fCollapse5 a 0) (pderiv (w1Sub 2) (topBSub P)) * r3
  have hN0 (s : Fin 5) (hs : 2 ≤ s.val) :
      rename (fCollapse5 ∘ lowerInitSub s) (wronskianSub P (w3Sub 0)) ≠ 0 :=
    f_lowerW_ne_zero h s _ (fun hk ↦ by subst hk; exact absurd hs (by decide))
      (fun _ ↦ hypN0SharedNV P h)
  have hGo := f_clearedUpperW1_ne_zero h (P := P) bSub
  by_cases hwall : rename blk0 (wronskianSub P (w3Sub 0)) = 0
  · have hb : rename blk0 (wronskianSub P bSub) ≠ 0 := fun hb ↦ hypBlock3DeadY0B P h hwall hb
    exact rename_eq_zero_of_sweep4_collapse_open h fCollapse5 0 4 (by decide) ![1, 2, 3]
      (by decide) (by decide) (by decide) (by decide)
      ![emptyInit, edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide)
      (edgeY5 0 4 (by decide)) tripleCollapse (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ![bSub, w3Sub 0, w3Sub 0] (by decide) (w3Sub 0) (by decide)
      (f_lowerA_ne_zero h)
      (by
        intro j; fin_cases j
        · exact f_lowerW_ne_zero h 1 _ (fun _ ↦ hb) (fun hk ↦ absurd hk (by decide))
        · exact hN0 2 (by decide)
        · exact hN0 3 (by decide))
      (hN0 4 (by decide)) _ hGo _ hvan
  · exact rename_eq_zero_of_sweep4_collapse_open h fCollapse5 0 4 (by decide) ![1, 2, 3]
      (by decide) (by decide) (by decide) (by decide)
      ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide)
      (edgeY5 0 4 (by decide)) tripleCollapse (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) (w3Sub 0) (by decide)
      (f_lowerA_ne_zero h)
      (by
        intro j; fin_cases j
        · exact f_lowerW_ne_zero h 1 _ (fun _ ↦ hwall) (fun hk ↦ absurd hk (by decide))
        · exact hN0 2 (by decide)
        · exact hN0 3 (by decide))
      (hN0 4 (by decide)) _ hGo _ hvan

/-- **Regime `I₁` is empty (kernel-checked).** No `AllDegCandidate` over an infinite field vanishes
on `D = {u₀ = u₁ = u₂ = u₃}`. -/
theorem gapRegimeI1 [Infinite K] : GapRegimeI1 K :=
  gapRegimeI1_of_hypTripleDeadY0Zero_of_jet hypTripleDeadY0Zero
    (fun _ h hT ↦ tripleZero_jetBracket h hT)

/-- **What remains of Stratum 5c after Regime `I₁`.** With `gapRegimeI1`, the three Leaf statements
`GapLeafAlphaC1Const`, `GapLeafAlphaC2`, `GapLeafBeta` exclude Stratum 5c for every `AllDegCandidate`
(instance of `allDegCandidate_not_levelInf_of_gaps`). -/
theorem allDegCandidate_not_levelInf_of_leafGaps [Infinite K] (gC1 : GapLeafAlphaC1Const K)
    (gC2 : GapLeafAlphaC2 K) (gβ : GapLeafBeta K) {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) : False :=
  allDegCandidate_not_levelInf_of_gaps gapRegimeI1 gC1 gC2 gβ h h5c

end JetProportional

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
