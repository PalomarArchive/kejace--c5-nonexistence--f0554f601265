module

public import Lean
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Delta

/-!
# Core engines for `Block3Nonvanish` (`Block3NonvanishCore`)

This file holds sections 1–5 (sweep engines, pair-hyperplane helpers, Claim I, propagation) of the
`Block3Nonvanish` development, split off so that the main theorem file stays tractable.
The original outline follows.


This module proves unconditionally over **ANY infinite field `K`** (arbitrary characteristic,
arbitrary degree `d ≤ 16`, ZERO Jacobians!) that for EVERY `AllDegCandidate P` and EVERY `s : Fin 4`:
```lean
∃ (x₁' : K) (f : NonTop4 → K),
  eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0
```
### Proof outline (pure-kernel, 4-hyperplane pigeonhole + triangular sweep)
1. **Nonconstant Rational Image & Triangular Sweep (`eval_zero_of_triangular_sweep`):**
   Any nonconstant rational function `p(t)/q(t)` over an infinite field `K` takes infinitely many
   values avoiding any finite bad set (6-line proof via domain property of `Polynomial K`).
   Chaining this 4 times along a lower-triangular 4-variable sweep proves that any `F : MvPolynomial NonTop4 K`
   vanishing on `upper r` along a coordinate collapse `φ` (injective on the 11 `< 4`-weight vertices of
   `upper r`) MUST vanish identically on all of `K^15`!
2. **Self-Pair Hyperplane Collapse (`ratio_only_dep_y_on_w2Pair`):**
   For any codim-1 `W₂`-hyperplane `H = {w_{a,b} = w_{a,c}}` with missing vertex `d` (`(a, {b,c}, d)`),
   if `W_{lagW3 d}(P) = 0` on `H`, placing `H` on `Q₅` with adjacent faces `s = d, t = d + 1` makes
   both `lower s` and `lower t` lie on `H` while `lower p, q, r` are 100% unconstrained.
   - Step 1 (`upper q`, `upper r` with `e_{s,t}`): forces `W_{lagW3 b}(P) = 0` and `W_{lagW3 c}(P) = 0` on `H`.
   - Step 2 (`upper t` with `e_{q,t}`): forces `B/A` on `H` independent of all 8 `bit_d = 0` vertices.
   - Step 3 (`upper q`, `upper r` with disjoint triangular sweeps): forces `B/A` on `H` independent of
     all `bit_d = 1` vertices except possibly `lagW3 a`, hence `B * (a₀ + a₁ y_a) = A * (b₀ + b₁ y_a)` on `H`!
3. **Component-1 Propagation (`wronskian_zero_propagate_pair`) & 4-Hyperplane Pigeonhole:**
   If `W_{lagW3 3}(P) = 0` on `N₃ = {w_{01} = w_{02}}`, `Q₅` propagation forces `W_{lagW3 d}(P) = 0` on
   all four Component-1 hyperplanes `N₃ = {w_{01}=w_{02}}`, `N₂ = {w_{01}=w_{03}}`, `N₁ = {w_{02}=w_{03}}`,
   `N₀ = {w_{12}=w_{13}}`. By multiaffinity, `(A, B)|_{N₀}` can vanish on at most ONE of `N₃, N₂, N₁`,
   so on at least TWO of `{N₃, N₂, N₁}` the `y₀`-ratio equals the `y₁`-ratio on `N₀`, forcing both to
   be the SAME constant `c₀ : K`! Then `B + c₀ A` vanishes on two of `{w_{01}=w_{02}, w_{01}=w_{03}, w_{02}=w_{03}}`,
   so `B + c₀ A = 0` identically, contradicting `coprime_topABSub`!
4. **Lift from `{w_{01} = w_{02}}` to `Block3(0)` (`wronskian_lagW3_ne_zero_on_block3_zero`):**
   Placing `w_{01} = w_{02} = w_{03}` on `Q₅` puts `lower 4` on `Block3(0)`, `lower 0` unconstrained,
   and `lower 1, 2, 3` all on `N₃ = {w_{01} = w_{02}}` (with `e_{k,4}` at slot `3`!). Since `W_{lagW3 3}(P) ≠ 0`
   on `N₃`, `upper 4` sweeps all of `K^15` diagonally, forcing `W_{lagW3 s}(P) ≠ 0` on `Block3(0)` for ALL `s : Fin 4`!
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

open Lean Elab Tactic Meta in
local elab "fin_decide" : tactic => do
  let g ← getMainGoal
  let g ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let lctx ← getLCtx
    let mut bad : FVarIdSet := {}
    let mut changed := true
    while changed do
      changed := false
      for decl in lctx do
        if decl.isImplementationDetail || bad.contains decl.fvarId then continue
        let ty ← instantiateMVars decl.type
        let mut isBad := false
        if ty.isSort then
          isBad := true
        else if (collectFVars {} ty).fvarIds.any (fun id => bad.contains id) then
          isBad := true
        else if let some val := decl.value? then
          let val ← instantiateMVars val
          if (collectFVars {} val).fvarIds.any (fun id => bad.contains id) then
            isBad := true
        if !isBad && (← isProp ty) then
          if ty.isForall then
            if !(← isProp ty.bindingDomain!) then isBad := true
          else if ty.isAppOf ``Exists then
            isBad := true
          if !isBad then
            if (ty.find? (fun e => e.isConstOf ``Finset.card || e.isConstOf ``Equiv.ofBijective ||
                e.isConstOf ``Function.Injective || e.isConstOf ``Function.Bijective)).isSome then
              isBad := true
        if isBad then
          bad := bad.insert decl.fvarId
          changed := true
    let addFVar (k : FVarIdSet) (id : FVarId) : MetaM FVarIdSet := do
      let mut keep := k
      let mut queue := [id]
      while !queue.isEmpty do
        let fv :: rest := queue | break
        queue := rest
        if keep.contains fv || bad.contains fv then continue
        keep := keep.insert fv
        if let some decl := lctx.find? fv then
          for x in (collectFVars {} (← instantiateMVars decl.type)).fvarIds do
            if !keep.contains x then queue := x :: queue
          if let some val := decl.value? then
            for x in (collectFVars {} (← instantiateMVars val)).fvarIds do
              if !keep.contains x then queue := x :: queue
      return keep
    let runWithKeep (useTrans : Bool) : MetaM MVarId := do
      let mut keep : FVarIdSet := {}
      for id in (collectFVars {} target).fvarIds do
        keep ← addFVar keep id
      if useTrans then
        let mut kchanged := true
        while kchanged do
          kchanged := false
          for decl in lctx do
            if decl.isImplementationDetail || bad.contains decl.fvarId || keep.contains decl.fvarId then continue
            let ty ← instantiateMVars decl.type
            if ← isProp ty then
              let fvs := (collectFVars {} ty).fvarIds
              if fvs.any (fun id => keep.contains id) then
                let mut okNew := true
                for id in fvs do
                  if !keep.contains id then
                    if let some d2 := lctx.find? id then
                      let ty2 ← instantiateMVars d2.type
                      if !(← isProp ty2) && !ty2.isAppOf ``Fin then
                        okNew := false
                if okNew then
                  let before := keep.size
                  keep ← addFVar keep decl.fvarId
                  if keep.size > before then kchanged := true
      else
        for decl in lctx do
          if decl.isImplementationDetail || bad.contains decl.fvarId || keep.contains decl.fvarId then continue
          let ty ← instantiateMVars decl.type
          if ← isProp ty then
            let fvs := (collectFVars {} ty).fvarIds
            if !fvs.isEmpty && fvs.all (fun id => keep.contains id) then
              keep := keep.insert decl.fvarId
      let mut g := g
      for decl in lctx.decls.toList.reverse do
        if let some d := decl then
          if !d.isImplementationDetail && !keep.contains d.fvarId then
            g ← g.withContext (g.tryClear d.fvarId)
      g ← g.withContext do
        let lctx1 ← getLCtx
        let mut lets : Array FVarId := #[]
        for decl in lctx1 do
          if !decl.isImplementationDetail && decl.isLet then
            lets := lets.push decl.fvarId
        if !lets.isEmpty then
          let mut g := g
          let target1 ← zetaDeltaFVars (← instantiateMVars (← g.getType)) lets
          g ← g.change target1
          for decl? in lctx1.decls.toList.reverse do
            if let some decl := decl? then
              if !decl.isImplementationDetail && !decl.isLet then
                let ty1 ← g.withContext (zetaDeltaFVars (← instantiateMVars decl.type) lets)
                if ty1 != decl.type then
                  g ← g.withContext (g.changeLocalDecl' decl.fvarId ty1)
          for decl? in (← g.withContext getLCtx).decls.toList.reverse do
            if let some d := decl? then
              if !d.isImplementationDetail && d.isLet then
                g ← g.withContext (g.tryClear d.fvarId)
          return g
        else
          return g
      g ← g.withContext do
        let lctx2 ← getLCtx
        let target2 ← instantiateMVars (← g.getType)
        let mut used : FVarIdSet := {}
        for id in (collectFVars {} target2).fvarIds do used := used.insert id
        for decl in lctx2 do
          if decl.isImplementationDetail then continue
          for id in (collectFVars {} (← instantiateMVars decl.type)).fvarIds do used := used.insert id
          if let some val := decl.value? then
            for id in (collectFVars {} (← instantiateMVars val)).fvarIds do used := used.insert id
        let mut props : List LocalDecl := []
        for decl in lctx2 do
          if decl.isImplementationDetail || decl.isLet then continue
          if !used.contains decl.fvarId && (← isProp decl.type) then
            props := props ++ [decl]
        if props.length ≥ 2 then
          let mut items : Array (Expr × Expr) := props.toArray.map (fun d => (d.type, mkFVar d.fvarId))
          while items.size > 1 do
            let mut next : Array (Expr × Expr) := #[]
            let mut idx := 0
            while idx < items.size do
              if idx + 1 < items.size then
                let (t1, v1) := items[idx]!
                let (t2, v2) := items[idx + 1]!
                next := next.push (← mkAppM ``And #[t1, t2], ← mkAppM ``And.intro #[v1, v2])
                idx := idx + 2
              else
                next := next.push items[idx]!
                idx := idx + 1
            items := next
          let (conjTy, conjVal) := items[0]!
          let (_, g') ← (← g.assert `hfin_conj conjTy conjVal).intro1P
          let mut g'' := g'
          for d in props.reverse do
            g'' ← g''.withContext (g''.tryClear d.fvarId)
          return g''
        else
          return g
      return g
    return runWithKeep
  let runWithKeep := g
  let saved ← saveState
  try
    let gStrict ← (← getMainGoal).withContext (runWithKeep false)
    replaceMainGoal [gStrict]
    evalTactic (← `(tactic| set_option synthInstance.maxSize 2048 in decide +revert))
  catch _ =>
    restoreState saved
    let gTrans ← (← getMainGoal).withContext (runWithKeep true)
    replaceMainGoal [gTrans]
    evalTactic (← `(tactic| set_option synthInstance.maxSize 2048 in decide +revert))

noncomputable section

section Block3Nonvanish

variable {K : Type*} [Field K]

/-! ## 1. Pure Algebraic Lemmas: Nonconstant Rational Image, Telescoping Ratio, Multiaffine Vanishing -/

/-- Over any infinite field `K`, if a rational function `-p(t) / q(t)` is nonconstant
(`∃ t₁ t₂, p(t₁) q(t₂) ≠ p(t₂) q(t₁)`), then as `t` ranges over `{t | q(t) ≠ 0 ∧ g(t) ≠ 0}`
(for any nonzero polynomial `g`), the values `-p(t) / q(t)` form an INFINITE set! -/
theorem rat_image_infinite [Infinite K] {p q g : Polynomial K}
    (hq : q ≠ 0) (hg : g ≠ 0)
    (hnc : ∃ t₁ t₂ : K, p.eval t₁ * q.eval t₂ ≠ p.eval t₂ * q.eval t₁) :
    ({z : K | ∃ t : K, q.eval t ≠ 0 ∧ g.eval t ≠ 0 ∧ -p.eval t / q.eval t = z}).Infinite := by
  classical
  intro hfin
  set S : Finset K := hfin.toFinset
  let R : Polynomial K := ∏ c ∈ S, (p + Polynomial.C c * q)
  have hR_zero : R = 0 := by
    by_contra hRne
    let bad : Set K := (R.roots.toFinset : Set K) ∪ (q.roots.toFinset : Set K) ∪ (g.roots.toFinset : Set K)
    have hbad_fin : bad.Finite :=
      ((Finset.finite_toSet _).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
    obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbad_fin).nonempty
    have hqt : q.eval t ≠ 0 := fun h0 ↦ ht (Set.mem_union_left _ (Set.mem_union_right _
      (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)))))
    have hgt : g.eval t ≠ 0 := fun h0 ↦ ht (Set.mem_union_right _
      (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg).mpr h0))))
    have hz_mem : -p.eval t / q.eval t ∈ S :=
      hfin.mem_toFinset.mpr ⟨t, hqt, hgt, rfl⟩
    have hRt : R.eval t = 0 := by
      dsimp only [R]; rw [Polynomial.eval_prod]
      refine Finset.prod_eq_zero hz_mem ?_
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, div_mul_cancel₀ _ hqt]
      ring
    exact ht (Set.mem_union_left _ (Set.mem_union_left _
      (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hRne).mpr hRt)))))
  obtain ⟨c, -, hc⟩ := Finset.prod_eq_zero_iff.mp hR_zero
  rcases hnc with ⟨t₁, t₂, hne⟩
  have h1 := congrArg (Polynomial.eval t₁) hc
  have h2 := congrArg (Polynomial.eval t₂) hc
  rw [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at h1 h2
  exact hne (by linear_combination q.eval t₂ * h1 - q.eval t₁ * h2)

/-- 1-variable polynomial vanishing on an infinite set is identically zero. -/
theorem poly_eq_zero_of_eval_zero_on_infinite {p : Polynomial K} {S : Set K}
    (hS : S.Infinite) (hvan : ∀ x ∈ S, p.eval x = 0) : p = 0 := by
  classical
  by_contra hp
  have hsub : S ⊆ (p.roots.toFinset : Set K) := fun x hx ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hvan x hx)))
  exact hS ((Finset.finite_toSet _).subset hsub)

/-- Telescoping ratio lemma over any infinite field `K` (arbitrary degree!):
if `A, B : MvPolynomial σ K` with `A ≠ 0` satisfy
`eval (update f j t) A * eval f B = eval (update f j t) B * eval f A` for all `j ∉ S`, all `f`, and all `t`,
then there exist `R_A R_B : MvPolynomial σ K` whose variables lie in `S` (i.e. `R_A.vars ⊆ S ∧ R_B.vars ⊆ S`)
with `R_A ≠ 0` such that `B * R_A = A * R_B`! -/
theorem ratio_depends_only_on_subset [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {A B : MvPolynomial σ K} (hAne : A ≠ 0) (S : Finset σ)
    (hindep : ∀ j : σ, j ∉ S → ∀ (f : σ → K) (t : K),
      eval (update f j t) A * eval f B = eval (update f j t) B * eval f A) :
    ∃ R_A R_B : MvPolynomial σ K, R_A ≠ 0 ∧
      (∀ v : σ, v ∉ S → R_A.degreeOf v = 0) ∧
      (∀ v : σ, v ∉ S → R_B.degreeOf v = 0) ∧
      B * R_A = A * R_B := by
  obtain ⟨g₀, hg₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAne
  let subS : σ → MvPolynomial σ K := fun j ↦ if j ∈ S then X j else C (g₀ j)
  let R_A : MvPolynomial σ K := aeval subS A
  let R_B : MvPolynomial σ K := aeval subS B
  have hRA_ne : R_A ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval g₀) h0
    dsimp only [R_A] at hev
    rw [map_zero, eval_aeval_eq] at hev
    have hfn : (fun j : σ ↦ eval g₀ (subS j)) = g₀ := by
      funext j; dsimp only [subS]; split_ifs <;> simp
    rw [hfn] at hev; exact hg₀ hev
  have hdeg0 (Q : MvPolynomial σ K) (v : σ) (hv : v ∉ S) : (aeval subS Q).degreeOf v = 0 := by
    rw [Q.as_sum, map_sum]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d _ ↦ ?_))
    rw [aeval_monomial, algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    have hprod_deg : (d.prod fun j e ↦ (subS j) ^ e).degreeOf v ≤
        ∑ j ∈ d.support, ((subS j) ^ d j).degreeOf v := degreeOf_prod_le _ _ _
    have hsum0 : (∑ j ∈ d.support, ((subS j) ^ d j).degreeOf v) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
        have hsub0 : (subS j).degreeOf v = 0 := by
          dsimp only [subS]; split_ifs with hj
          · exact MvPolynomial.degreeOf_X_of_ne (fun heq ↦ hv (heq ▸ hj))
          · simp
        rw [hsub0, mul_zero]
    rw [hsum0] at hprod_deg; exact hprod_deg
  refine ⟨R_A, R_B, hRA_ne, hdeg0 A, hdeg0 B, ?_⟩
  let D : MvPolynomial σ K := B * R_A - A * R_B
  suffices hD0 : D = 0 from sub_eq_zero.mp hD0
  let l : List σ := (Finset.univ \ S).toList
  have hl_mem (j : σ) : j ∈ l ↔ j ∉ S := by
    simp [l, Finset.mem_toList]
  let stepSub (k : ℕ) : σ → MvPolynomial σ K := fun j ↦
    if j ∈ S then X j
    else if j ∈ l.take k then X j
    else C (g₀ j)
  let stepA (k : ℕ) : MvPolynomial σ K := aeval (stepSub k) A
  have hstepA_ne (k : ℕ) : stepA k ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval g₀) h0
    dsimp only [stepA] at hev
    rw [map_zero, eval_aeval_eq] at hev
    have hfn : (fun j : σ ↦ eval g₀ (stepSub k j)) = g₀ := by
      funext j; dsimp only [stepSub]; split_ifs <;> simp
    rw [hfn] at hev; exact hg₀ hev
  let ProdA : MvPolynomial σ K := ∏ k ∈ Finset.range (l.length + 1), stepA k
  have hProdA_ne : ProdA ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hstepA_ne k
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProdA_ne fun f hf ↦ ?_
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  let pt (k : ℕ) : σ → K := fun j ↦ eval f (stepSub k j)
  have hpt_A (k : ℕ) (hk : k ≤ l.length) : eval (pt k) A ≠ 0 := by
    have h1 := hf k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    dsimp only [stepA] at h1; rwa [eval_aeval_eq] at h1
  have hpt0 : pt 0 = fun j ↦ eval f (subS j) := by
    funext j; dsimp only [pt, stepSub, subS]; simp only [List.take_zero, List.not_mem_nil, ↓reduceIte]
  have hpt_end : pt l.length = f := by
    funext j; dsimp only [pt, stepSub]
    by_cases hj : j ∈ S
    · simp [hj]
    · have hmem : j ∈ l.take l.length := by rw [List.take_length]; exact (hl_mem j).mpr hj
      rw [ite_eq_right hj, ite_eq_left hmem, eval_X]
  have hchain : ∀ k ≤ l.length,
      eval (pt k) B * eval (pt 0) A = eval (pt k) A * eval (pt 0) B := by
    intro k hk
    induction k with
    | zero => ring
    | succ k ih =>
      have hk_lt : k < l.length := Nat.lt_of_succ_le hk
      have hih := ih (Nat.le_of_lt hk_lt)
      set j₀ : σ := l[k]'hk_lt
      have hj₀_not : j₀ ∉ S := (hl_mem j₀).mp (List.getElem_mem hk_lt)
      have hpt_succ : pt (k + 1) = update (pt k) j₀ (f j₀) := by
        funext j; dsimp only [pt, stepSub]
        by_cases hj : j = j₀
        · subst hj; rw [update_self]
          have hmem : j₀ ∈ l.take (k + 1) := by
            rw [List.take_succ_eq_append_getElem hk_lt, List.mem_append]; exact Or.inr (List.mem_singleton_self _)
          simp [hj₀_not, hmem]
        · rw [update_of_ne hj]
          by_cases hS : j ∈ S
          · simp [hS]
          · have hiff : j ∈ l.take (k + 1) ↔ j ∈ l.take k := by
              rw [List.take_succ_eq_append_getElem hk_lt, List.mem_append, List.mem_singleton]
              exact ⟨fun h ↦ h.resolve_right hj, Or.inl⟩
            simp [hS, hiff]
      have hstep := hindep j₀ hj₀_not (pt k) (f j₀)
      rw [← hpt_succ] at hstep
      have hAk_ne : eval (pt k) A ≠ 0 := hpt_A k (Nat.le_of_lt hk_lt)
      have hmul : eval (pt k) A * (eval (pt (k + 1)) B * eval (pt 0) A - eval (pt (k + 1)) A * eval (pt 0) B) = 0 := by
        linear_combination -eval (pt 0) A * hstep + eval (pt (k + 1)) A * hih
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hAk_ne)
  have hfin_eq := hchain l.length le_rfl
  rw [hpt_end, hpt0] at hfin_eq
  dsimp only [D, R_A, R_B]
  rw [map_sub, map_mul, map_mul, eval_aeval_eq, eval_aeval_eq]
  exact sub_eq_zero.mpr hfin_eq

/-- A polynomial of degree `≤ 1` in `u` vanishing on `{f u = f v}` AND on `{f u = f w}` (for 3
distinct variables `u, v, w`) is identically zero! -/
theorem eq_zero_of_deg_le_one_vanish_two_eqs [Infinite K] {σ : Type*} [Fintype σ] [DecidableEq σ]
    {F : MvPolynomial σ K} {u v w : σ} (hu : F.degreeOf u ≤ 1)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (h1 : ∀ f : σ → K, f u = f v → eval f F = 0)
    (h2 : ∀ f : σ → K, f u = f w → eval f F = 0) :
    F = 0 := by
  have hsplit := eq_X_mul_pderiv_add_evalZeroVar hu
  have hF1_zero : pderiv u F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (sub_ne_zero.mpr (fun heq ↦ hvw (X_injective heq)) : (X v - X w : MvPolynomial σ K) ≠ 0) fun f hf ↦ ?_
    rw [map_sub, eval_X, eval_X] at hf
    have hev1 := h1 (update f u (f v)) (by simp [update_of_ne huv.symm])
    have hev2 := h2 (update f u (f w)) (by simp [update_of_ne huw.symm])
    have hlin1 := eval_update_of_degreeOf_le_one hu f (f v)
    have hlin2 := eval_update_of_degreeOf_le_one hu f (f w)
    have hmul : (f v - f w) * eval f (pderiv u F) = 0 := by
      linear_combination hev1 - hev2 - hlin1 + hlin2
    exact (mul_eq_zero.mp hmul).resolve_left hf
  have hF0_zero : evalZeroVar u F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial σ K) ≠ 0) fun f _ ↦ ?_
    have hev1 := h1 (update f u (f v)) (by simp [update_of_ne huv.symm])
    have hlin1 := eval_update_of_degreeOf_le_one hu f (f v)
    rw [hF1_zero, map_zero, mul_zero, zero_add] at hlin1
    have h0 : eval f (evalZeroVar u F) = eval (update f u 0) F := by
      rw [evalZeroVar, eval_aeval_eq]
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun x ↦ ?_)
      by_cases hx : x = u
      · subst hx; simp
      · simp [hx, update_of_ne hx]
    rw [h0]; exact hlin1.symm.trans hev1
  rw [hsplit, hF1_zero, hF0_zero, mul_zero, add_zero]

/-! ## 2. Universal Triangular 4-Variable Sweep Engine on `Q₅` -/

/-- General collapsed upper-face profile for ANY coordinate collapse `φ : InitialVertex 4 → InitialVertex 4`. -/
def collapseUpperProf (P : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4)
    (a : InitialData 4 K) (r : Fin 5) (v : NonTop4) : K :=
  if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
    a (φ ⟨Fin.insertNth r true v.1, hw⟩)
  else
    -eval (a ∘ φ) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) /
      eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))

theorem weight_insertNth_true' (r : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth r true v) = Cube.weight v + 1 := by
  revert r v; decide

theorem missCoord_insertNth_true_wt3' (r : Fin 5) (v : Vertex 4) (hw : Cube.weight v = 3) :
    missCoord (Fin.insertNth r true v) = r.succAbove (lagW3Idx v) := by
  revert r v hw; decide

theorem lagW3_lagW3Idx' (v : Vertex 4) (hw : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v hw; decide

/-- **Master Triangular Sweep Engine (`eval_zero_of_triangular_sweep`):**
Suppose `φ : InitialVertex 4 → InitialVertex 4` is a coordinate collapse on `Q₅`, `r : Fin 5`,
and `π : Fin 4 ≃ Fin 4` is a sweep order with 4 distinct variables `v : Fin 4 → InitialVertex 4`
such that:
1. `φ` is injective on the 11 `< 4`-weight vertices of `upper r`,
2. none of `v 0..3` lands in `φ '' (upper_lt r)`,
3. **Lower-triangularity:** for `i < j : Fin 4`, `v j` does NOT appear in `φ '' (lower (r.succAbove (π i)))`,
4. at `a₀`, all 5 `lowerA4 (a₀ ∘ φ) k ≠ 0`, AND for each `i : Fin 4`, the univariate rational function
   `t ↦ -lowerB4 (update a₀ (v i) t ∘ φ) (r.succAbove (π i)) / lowerA4 (...)` is NONCONSTANT!
Then if `F : MvPolynomial NonTop4 K` vanishes at `collapseUpperProf P φ a r` on some nonempty
Zariski-open locus `eval a Gopen ≠ 0` (with `eval a₀ Gopen ≠ 0`) whenever `∀ k, eval (a ∘ φ) (lowerA4 k) ≠ 0`,
then **`F = 0` IDENTICALLY**! -/
theorem eval_zero_of_triangular_sweep [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5)
    (π : Fin 4 ≃ Fin 4) (v : Fin 4 → InitialVertex 4)
    (hφ_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_inj : Function.Injective v)
    (hv_not_up : ∀ (i : Fin 4) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 4), i < j → ∀ u : NonTop4,
      φ (lowerInitSub (r.succAbove (π i)) u) ≠ v j)
    (Gopen : MvPolynomial (InitialVertex 4) K)
    (a₀ : InitialData 4 K) (ha₀_G : eval a₀ Gopen ≠ 0)
    (ha₀_low : ∀ k : Fin 5, eval (a₀ ∘ φ) (lowerA4 (polyFn P) k) ≠ 0)
    (hnc : ∀ i : Fin 4, ∃ t₁ t₂ : K,
      eval (update a₀ (v i) t₁ ∘ φ) (lowerB4 (polyFn P) (r.succAbove (π i))) *
        eval (update a₀ (v i) t₂ ∘ φ) (lowerA4 (polyFn P) (r.succAbove (π i))) ≠
      eval (update a₀ (v i) t₂ ∘ φ) (lowerB4 (polyFn P) (r.succAbove (π i))) *
        eval (update a₀ (v i) t₁ ∘ φ) (lowerA4 (polyFn P) (r.succAbove (π i))))
    (F : MvPolynomial NonTop4 K)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ k : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    F = 0 := by
  classical
  -- Step 1: Build polynomial `P_nc i : MvPolynomial (InitialVertex 4) K` certifying nonconstancy in `v i`
  -- at any `a`! Actually we use the 2-point difference `B(a[v i := t₁]) * A(a[v i := t₂]) - B(a[v i := t₂]) * A(a[v i := t₁])`
  -- with the FIXED witnesses `(t₁ i, t₂ i)` from `hnc`!
  choose t₁ t₂ ht_nc using hnc
  let subConst (w₀ : InitialVertex 4) (c : K) : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun w ↦ if w = w₀ then C c else X w
  let P_nc (i : Fin 4) : MvPolynomial (InitialVertex 4) K :=
    aeval (subConst (v i) (t₁ i)) (rename φ (lowerB4 (polyFn P) (r.succAbove (π i)))) *
      aeval (subConst (v i) (t₂ i)) (rename φ (lowerA4 (polyFn P) (r.succAbove (π i)))) -
    aeval (subConst (v i) (t₂ i)) (rename φ (lowerB4 (polyFn P) (r.succAbove (π i)))) *
      aeval (subConst (v i) (t₁ i)) (rename φ (lowerA4 (polyFn P) (r.succAbove (π i))))
  have hev_subConst (w₀ : InitialVertex 4) (c : K) (a : InitialData 4 K) (R : MvPolynomial (InitialVertex 4) K) :
      eval a (aeval (subConst w₀ c) R) = eval (update a w₀ c) R := by
    rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [subConst]; by_cases hw : w = w₀
    · subst hw; simp
    · simp [hw, update_of_ne hw]
  have hPnc_a₀ (i : Fin 4) : eval a₀ (P_nc i) ≠ 0 := by
    dsimp only [P_nc]
    rw [map_sub, map_mul, map_mul, hev_subConst, hev_subConst, hev_subConst, hev_subConst,
      eval_rename, eval_rename, eval_rename, eval_rename]
    exact sub_ne_zero.mpr (ht_nc i)
  let ProdOpen : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ k : Fin 5, rename φ (lowerA4 (polyFn P) k)) * (∏ i : Fin 4, P_nc i)
  have hProdOpen_ne : ProdOpen ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval a₀) h0
    dsimp only [ProdOpen] at hev
    rw [map_zero, map_mul, map_mul, map_prod, map_prod] at hev
    have h1 : (∏ k : Fin 5, eval a₀ (rename φ (lowerA4 (polyFn P) k))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ by rw [eval_rename]; exact ha₀_low k
    have h2 : (∏ i : Fin 4, eval a₀ (P_nc i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ hPnc_a₀ i
    exact mul_ne_zero (mul_ne_zero ha₀_G h1) h2 hev
  -- Step 2: For ANY fixed `a` in `{ProdOpen ≠ 0}`, prove `Fz a = 0` by 4-step triangular sweep!
  have hall_z (z : Fin 4 → K) :
      aeval (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          X (φ ⟨Fin.insertNth r true u.1, hw⟩)
        else C (z (lagW3Idx u.1))) F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProdOpen_ne fun a ha ↦ ?_
    dsimp only [ProdOpen] at ha
    rw [map_mul, map_mul, map_prod, map_prod] at ha
    have ha_G : eval a Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have ha_low (k : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
      have hk := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2) k (Finset.mem_univ k)
      rwa [eval_rename] at hk
    have ha_nc (i : Fin 4) : eval a (P_nc i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) i (Finset.mem_univ i)
    -- Define `mkA (t : Fin 4 → K)` updating `a` at `v 0, v 1, v 2, v 3` to `t 0, t 1, t 2, t 3`:
    let mkA (t : Fin 4 → K) : InitialData 4 K := fun w ↦
      if w = v 0 then t 0
      else if w = v 1 then t 1
      else if w = v 2 then t 2
      else if w = v 3 then t 3
      else a w
    let subT : InitialVertex 4 → MvPolynomial (Fin 4) K := fun w ↦
      if w = v 0 then X 0
      else if w = v 1 then X 1
      else if w = v 2 then X 2
      else if w = v 3 then X 3
      else C (a w)
    have hsubT_ev (t : Fin 4 → K) (R : MvPolynomial (InitialVertex 4) K) :
        eval t (aeval subT R) = eval (mkA t) R := by
      rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
      dsimp only [subT, mkA]; split_ifs <;> simp
    have hmkA_self : mkA (fun i ↦ a (v i)) = a := by
      funext w; dsimp only [mkA]; split_ifs with h0 h1 h2 h3
      · rw [h0]
      · rw [h1]
      · rw [h2]
      · rw [h3]
      · rfl
    -- `A_m i`, `B_m i` in `MvPolynomial (Fin 4) K` depend ONLY on `X 0 .. X i`!
    let A_m (i : Fin 4) : MvPolynomial (Fin 4) K := aeval subT (rename φ (lowerA4 (polyFn P) (r.succAbove (π i))))
    let B_m (i : Fin 4) : MvPolynomial (Fin 4) K := aeval subT (rename φ (lowerB4 (polyFn P) (r.succAbove (π i))))
    let G_t : MvPolynomial (Fin 4) K :=
      aeval subT Gopen * aeval subT (rename φ (lowerA4 (polyFn P) r)) *
      ∏ i : Fin 4, aeval subT (P_nc i)
    have hGt_ne : G_t ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun i ↦ a (v i))) h0
      dsimp only [G_t] at hev
      rw [map_zero, map_mul, map_mul, map_prod] at hev
      simp_rw [hsubT_ev, hmkA_self, eval_rename] at hev
      have hprod : (∏ i : Fin 4, eval a (P_nc i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_nc i
      exact mul_ne_zero (mul_ne_zero ha_G (ha_low r)) hprod hev
    have hAm_ne (i : Fin 4) : A_m i ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun j ↦ a (v j))) h0
      dsimp only [A_m] at hev
      rw [map_zero, hsubT_ev, hmkA_self, eval_rename] at hev
      exact ha_low (r.succAbove (π i)) hev
    -- Lower-triangularity: `A_m i` and `B_m i` agree at any two `t, t'` matching on `≤ i`!
    have hAB_tri (i : Fin 4) (t t' : Fin 4 → K) (heq : ∀ j : Fin 4, j ≤ i → t j = t' j) :
        eval t (A_m i) = eval t' (A_m i) ∧ eval t (B_m i) = eval t' (B_m i) := by
      have hcomp : (mkA t ∘ φ ∘ lowerInitSub (r.succAbove (π i))) =
          (mkA t' ∘ φ ∘ lowerInitSub (r.succAbove (π i))) := by
        funext u; dsimp only [Function.comp_apply, mkA]
        set w := φ (lowerInitSub (r.succAbove (π i)) u)
        have hlt_ne (j : Fin 4) (hij : i < j) : w ≠ v j := hv_tri i j hij u
        by_cases h0 : w = v 0
        · rw [ite_eq_left h0, ite_eq_left h0]; exact heq 0 (Fin.zero_le i)
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases h1 : w = v 1
          · rw [ite_eq_left h1, ite_eq_left h1]
            have hle : (1 : Fin 4) ≤ i := not_lt.mp fun hlt ↦ hlt_ne 1 hlt h1
            exact heq 1 hle
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : w = v 2
            · rw [ite_eq_left h2, ite_eq_left h2]
              have hle : (2 : Fin 4) ≤ i := not_lt.mp fun hlt ↦ hlt_ne 2 hlt h2
              exact heq 2 hle
            · rw [ite_eq_right h2, ite_eq_right h2]
              by_cases h3 : w = v 3
              · rw [ite_eq_left h3, ite_eq_left h3]
                have hle : (3 : Fin 4) ≤ i := not_lt.mp fun hlt ↦ hlt_ne 3 hlt h3
                exact heq 3 hle
              · rw [ite_eq_right h3, ite_eq_right h3]
      constructor
      · dsimp only [A_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename,
          lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; exact congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) hcomp
      · dsimp only [B_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename,
          lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; exact congrArg (fun g ↦ MvPolynomial.eval g (topBSub P)) hcomp
    -- Define `Fz : MvPolynomial (Fin 4) K` in the `π`-reordered `z`-variables (`X i` = `z (π i)`)!
    let Fz : MvPolynomial (Fin 4) K :=
      aeval (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          C (a (φ ⟨Fin.insertNth r true u.1, hw⟩))
        else X (π.symm (lagW3Idx u.1))) F
    have hFz_ev (w : Fin 4 → K) :
        eval w Fz = eval (fun u : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
            a (φ ⟨Fin.insertNth r true u.1, hw⟩)
          else w (π.symm (lagW3Idx u.1))) F := by
      dsimp only [Fz]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
      split_ifs <;> simp
    have hFz_van_t (t : Fin 4 → K) (htG : eval t G_t ≠ 0) (htA : ∀ i : Fin 4, eval t (A_m i) ≠ 0) :
        eval (fun i : Fin 4 ↦ -eval t (B_m i) / eval t (A_m i)) Fz = 0 := by
      dsimp only [G_t] at htG
      rw [map_mul, map_mul, hsubT_ev, hsubT_ev, eval_rename] at htG
      have hG_mk : eval (mkA t) Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htG).1).1
      have hlow_mk (k : Fin 5) : eval (mkA t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
        by_cases hkr : k = r
        · subst hkr; exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htG).1).2
        · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hkr
          have h1 := htA (π.symm s)
          dsimp only [A_m] at h1
          rwa [hsubT_ev, eval_rename, Equiv.apply_symm_apply] at h1
      have hvan_mk := hvan (mkA t) hG_mk hlow_mk
      rw [hFz_ev]
      refine (congrArg (fun g ↦ MvPolynomial.eval g F) ?_).trans hvan_mk
      funext u; dsimp only [collapseUpperProf]
      split_ifs with hw
      · dsimp only [mkA]
        rw [ite_eq_right (hv_not_up 0 u hw), ite_eq_right (hv_not_up 1 u hw),
            ite_eq_right (hv_not_up 2 u hw), ite_eq_right (hv_not_up 3 u hw)]
      · have hw3 : Cube.weight u.1 = 3 := by
          have h1 := weight_insertNth_true' r u.1
          have hle := Cube.CountingCompletion.weight_le u.1
          have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        have hmiss := missCoord_insertNth_true_wt3' r u.1 hw3
        dsimp only [A_m, B_m]
        rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename, Equiv.apply_symm_apply, hmiss]
    -- Show `Fz = 0` by backward elimination over `Fin 4` using `rat_image_infinite`!
    -- Helper: for any `Q : MvPolynomial (Fin 4) K` nonzero, we can peel off `t 0`, `t 1`, `t 2`, `t 3`!
    -- Even cleaner: prove for every `t₀` avoiding `G_t · ∏ A_m` (projected onto `t 0`), ...
    -- Let `M : MvPolynomial (Fin 4) K := G_t * ∏ i : Fin 4, A_m i ≠ 0`!
    let M : MvPolynomial (Fin 4) K := G_t * ∏ i : Fin 4, A_m i
    have hM_ne : M ≠ 0 := mul_ne_zero hGt_ne (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hAm_ne i)
    -- Helper: given a nonzero `R : MvPolynomial (Fin 4) K` and a partial assignment `t`,
    -- `mkPoly i t R : Polynomial K` substitutes `X` at `i` and `C (t j)` elsewhere!
    let mkPoly (i : Fin 4) (t : Fin 4 → K) (R : MvPolynomial (Fin 4) K) : Polynomial K :=
      aeval (fun j : Fin 4 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) R
    have hmkPoly_ev (i : Fin 4) (t : Fin 4 → K) (R : MvPolynomial (Fin 4) K) (x : K) :
        (mkPoly i t R).eval x = eval (update t i x) R := by
      dsimp only [mkPoly]
      have h1 : (aeval (fun j : Fin 4 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) R).eval x =
          eval (fun j ↦ (if j = i then Polynomial.X else Polynomial.C (t j)).eval x) R := by
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, update_of_ne hj]
    -- Helper: if `eval t (aeval subT (P_nc i)) ≠ 0`, then `(mkPoly i t (B_m i), mkPoly i t (A_m i))` is nonconstant!
    have hnc_at (i : Fin 4) (t : Fin 4 → K) (hP : eval t (aeval subT (P_nc i)) ≠ 0) :
        ∃ x₁ x₂ : K, (mkPoly i t (B_m i)).eval x₁ * (mkPoly i t (A_m i)).eval x₂ ≠
          (mkPoly i t (B_m i)).eval x₂ * (mkPoly i t (A_m i)).eval x₁ := by
      refine ⟨t₁ i, t₂ i, ?_⟩
      rw [hmkPoly_ev, hmkPoly_ev, hmkPoly_ev, hmkPoly_ev]
      rw [hsubT_ev] at hP
      dsimp only [P_nc] at hP
      rw [map_sub, map_mul, map_mul, hev_subConst, hev_subConst, hev_subConst, hev_subConst,
        eval_rename, eval_rename, eval_rename, eval_rename] at hP
      have hupd (x : K) : mkA (update t i x) = update (mkA t) (v i) x := by
        funext w; dsimp only [mkA]
        by_cases hw : w = v i
        · subst hw; rw [update_self]
          match i with
          | 0 => simp
          | 1 => simp [show v 1 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide)]
          | 2 => simp [show v 2 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide),
                       show v 2 ≠ v 1 from fun h ↦ absurd (hv_inj h) (by decide)]
          | 3 => simp [show v 3 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide),
                       show v 3 ≠ v 1 from fun h ↦ absurd (hv_inj h) (by decide),
                       show v 3 ≠ v 2 from fun h ↦ absurd (hv_inj h) (by decide)]
        · rw [update_of_ne hw]
          split_ifs with h0 h1 h2 h3
          · have hne : (0 : Fin 4) ≠ i := fun heq ↦ hw (heq ▸ h0)
            rw [update_of_ne hne]
          · have hne : (1 : Fin 4) ≠ i := fun heq ↦ hw (heq ▸ h1)
            rw [update_of_ne hne]
          · have hne : (2 : Fin 4) ≠ i := fun heq ↦ hw (heq ▸ h2)
            rw [update_of_ne hne]
          · have hne : (3 : Fin 4) ≠ i := fun heq ↦ hw (heq ▸ h3)
            rw [update_of_ne hne]
          · rfl
      dsimp only [A_m, B_m]
      simp_rw [hsubT_ev, eval_rename, hupd]
      exact sub_ne_zero.mp hP
    -- Helper: for any `t : Fin 4 → K` with `eval t M ≠ 0`, `mkPoly i t M ≠ 0`, `mkPoly i t (A_m i) ≠ 0`,
    -- and `mkPoly i t (B_m i) / mkPoly i t (A_m i)` is nonconstant!
    have hstep_inf (i : Fin 4) (t : Fin 4 → K) (htM : eval t M ≠ 0) :
        ({z : K | ∃ x : K, eval (update t i x) M ≠ 0 ∧
          -eval (update t i x) (B_m i) / eval (update t i x) (A_m i) = z}).Infinite := by
      have hMt : mkPoly i t M ≠ 0 := fun h0 ↦ htM (by
        have := congrArg (Polynomial.eval (t i)) h0
        rwa [Polynomial.eval_zero, hmkPoly_ev, update_eq_self] at this)
      have hAi_ne : eval t (A_m i) ≠ 0 := by
        dsimp only [M] at htM
        rw [map_mul, map_prod] at htM
        exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).2) i (Finset.mem_univ i)
      have hAit : mkPoly i t (A_m i) ≠ 0 := fun h0 ↦ hAi_ne (by
        have := congrArg (Polynomial.eval (t i)) h0
        rwa [Polynomial.eval_zero, hmkPoly_ev, update_eq_self] at this)
      have hPnc_t : eval t (aeval subT (P_nc i)) ≠ 0 := by
        dsimp only [M, G_t] at htM
        rw [map_mul, map_mul, map_prod] at htM
        exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).2) i (Finset.mem_univ i)
      have hinf := rat_image_infinite hAit hMt (hnc_at i t hPnc_t)
      refine hinf.mono fun z hz ↦ ?_
      rcases hz with ⟨x, _, hMx, hzx⟩
      rw [hmkPoly_ev] at hMx
      rw [hmkPoly_ev, hmkPoly_ev] at hzx
      exact ⟨x, hMx, hzx⟩
    -- Now prove `Fz = 0` in 4 crisp steps (peeling coordinates 3, 2, 1, 0)!
    have hFz0 : Fz = 0 := by
      -- Step A: For ANY `t` with `eval t M ≠ 0`, `Fz` vanishes at `(z0(t), z1(t), z2(t), y3)` for ALL `y3`!
      have h3 (t : Fin 4 → K) (htM : eval t M ≠ 0) (y3 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0),
                  -eval t (B_m 1) / eval t (A_m 1),
                  -eval t (B_m 2) / eval t (A_m 2), y3 ] Fz = 0 := by
        let w : Fin 4 → K := ![ -eval t (B_m 0) / eval t (A_m 0),
                                -eval t (B_m 1) / eval t (A_m 1),
                                -eval t (B_m 2) / eval t (A_m 2), 0 ]
        have hp0 : mkPoly 3 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 3 t htM) fun z3 hz3 ↦ ?_
          rcases hz3 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hG' : eval (update t 3 x) G_t ≠ 0 := by
            dsimp only [M] at hMx; rw [map_mul] at hMx; exact (mul_ne_zero_iff.mp hMx).1
          have hA' (i : Fin 4) : eval (update t 3 x) (A_m i) ≠ 0 := by
            dsimp only [M] at hMx; rw [map_mul, map_prod] at hMx
            exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hMx).2) i (Finset.mem_univ i)
          have hv := hFz_van_t (update t 3 x) hG' hA'
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 =>
            have htri := hAB_tri 0 (update t 3 x) t (fun k hk ↦ update_of_ne (by omega) _ _)
            simp [w, htri.1, htri.2]
          | 1 =>
            have htri := hAB_tri 1 (update t 3 x) t (fun k hk ↦ update_of_ne (by omega) _ _)
            simp [w, htri.1, htri.2]
          | 2 =>
            have htri := hAB_tri 2 (update t 3 x) t (fun k hk ↦ update_of_ne (by omega) _ _)
            simp [w, htri.1, htri.2]
          | 3 => simp [w]
        have hev := congrArg (Polynomial.eval y3) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w] | 3 => simp [w]
      -- Step B: For ANY `t` with `eval t M ≠ 0`, `Fz` vanishes at `(z0(t), z1(t), y2, y3)` for ALL `y2, y3`!
      have h2 (t : Fin 4 → K) (htM : eval t M ≠ 0) (y2 y3 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0),
                  -eval t (B_m 1) / eval t (A_m 1), y2, y3 ] Fz = 0 := by
        let w : Fin 4 → K := ![ -eval t (B_m 0) / eval t (A_m 0),
                                -eval t (B_m 1) / eval t (A_m 1), 0, y3 ]
        have hp0 : mkPoly 2 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 2 t htM) fun z2 hz2 ↦ ?_
          rcases hz2 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hv := h3 (update t 2 x) hMx y3
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 =>
            have htri := hAB_tri 0 (update t 2 x) t (fun k hk ↦ update_of_ne (by omega) _ _)
            simp [w, htri.1, htri.2]
          | 1 =>
            have htri := hAB_tri 1 (update t 2 x) t (fun k hk ↦ update_of_ne (by omega) _ _)
            simp [w, htri.1, htri.2]
          | 2 => simp [w]
          | 3 => simp [w]
        have hev := congrArg (Polynomial.eval y2) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w] | 3 => simp [w]
      -- Step C: For ANY `t` with `eval t M ≠ 0`, `Fz` vanishes at `(z0(t), y1, y2, y3)` for ALL `y1, y2, y3`!
      have h1 (t : Fin 4 → K) (htM : eval t M ≠ 0) (y1 y2 y3 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0), y1, y2, y3 ] Fz = 0 := by
        let w : Fin 4 → K := ![ -eval t (B_m 0) / eval t (A_m 0), 0, y2, y3 ]
        have hp0 : mkPoly 1 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 1 t htM) fun z1 hz1 ↦ ?_
          rcases hz1 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hv := h2 (update t 1 x) hMx y2 y3
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 =>
            have htri := hAB_tri 0 (update t 1 x) t (fun k hk ↦ update_of_ne (by omega) _ _)
            simp [w, htri.1, htri.2]
          | 1 => simp [w]
          | 2 => simp [w]
          | 3 => simp [w]
        have hev := congrArg (Polynomial.eval y1) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w] | 3 => simp [w]
      -- Step D: Pick ANY `t₀` with `eval t₀ M ≠ 0`, peel coordinate 0 -> `eval y Fz = 0` for ALL `y : Fin 4 → K`!
      obtain ⟨t₀, ht₀M⟩ := CubeType.exists_eval_ne_zero_iff.mpr hM_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 4) K) ≠ 0) fun y _ ↦ ?_
      let w : Fin 4 → K := ![ 0, y 1, y 2, y 3 ]
      have hp0 : mkPoly 0 w Fz = 0 := by
        refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 0 t₀ ht₀M) fun z0 hz0 ↦ ?_
        rcases hz0 with ⟨x, hMx, rfl⟩
        rw [hmkPoly_ev]
        have hv := h1 (update t₀ 0 x) hMx (y 1) (y 2) (y 3)
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w] | 3 => simp [w]
      have hev := congrArg (Polynomial.eval (y 0)) hp0
      rw [Polynomial.eval_zero, hmkPoly_ev] at hev
      refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
      funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w] | 3 => simp [w]
    -- Evaluate `hFz0` at `z ∘ π` to close `hall_z`!
    have hev := congrArg (MvPolynomial.eval (fun i ↦ z (π i))) hFz0
    rw [map_zero, hFz_ev] at hev
    rw [eval_aeval_eq]
    refine (congrArg (fun g ↦ MvPolynomial.eval g F) ?_).trans hev
    funext u; split_ifs with hw
    · rw [eval_X]
    · rw [eval_C, Equiv.apply_symm_apply]
  -- Step 3: Since `φ` is injective on `upper_lt r`, lift ANY `g : NonTop4 → K` to conclude `F = 0`!
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  let S := {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4}
  let emb : S → InitialVertex 4 := fun u ↦ φ ⟨Fin.insertNth r true u.1.1, u.2⟩
  let a : InitialData 4 K := fun w ↦ if hex : ∃ u : S, emb u = w then g hex.choose.1 else 0
  have hev := congrArg (MvPolynomial.eval a) (hall_z (fun s ↦ g ⟨lagW3 s, lagW3_ne_top4V s⟩))
  rw [map_zero, eval_aeval_eq] at hev
  refine (congrArg (fun f' ↦ MvPolynomial.eval f' F) ?_).trans hev
  funext u; split_ifs with hw
  · rw [eval_X]
    have hex : ∃ u' : S, emb u' = emb ⟨u, hw⟩ := ⟨⟨u, hw⟩, rfl⟩
    change g u = a (emb ⟨u, hw⟩)
    simp only [a, hex, ↓reduceDIte]
    exact congrArg (fun u' : S ↦ g u'.1) (hφ_inj hex.choose_spec).symm
  · rw [eval_C]
    have hw3 : Cube.weight u.1 = 3 := by
      have h1 := weight_insertNth_true' r u.1
      have hle := Cube.CountingCompletion.weight_le u.1
      have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
      omega
    exact congrArg g (Subtype.ext (lagW3_lagW3Idx' u.1 hw3).symm)

/-! ## 3. Codim-1 `W₂`-Hyperplanes `w2Pair` on `Q₄` and `Q₅` -/

/-- Weight-2 vertex in `NonTop4` with bits `a, b` set to `true` (`a ≠ b`). -/
def w2Sub (a b : Fin 4) (hab : a ≠ b) : NonTop4 :=
  ⟨fun k : Fin 4 ↦ decide (k = a ∨ k = b), by revert a b hab; decide⟩

/-- Weight-2 initial vertex in `InitialVertex 4` with bits `p, q` set to `true` (`p ≠ q`). -/
def w2Init (p q : Fin 5) (hpq : p ≠ q) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = p ∨ k = q), by revert p q hpq; decide⟩

/-- Pair-collapse on `NonTop4`: collapses `u₂ ↦ u₁`. -/
def pairCollapse4 (u₁ u₂ : NonTop4) (v : NonTop4) : NonTop4 :=
  if v = u₂ then u₁ else v

/-- Pair-collapse on `InitialVertex 4`: collapses `e₂ ↦ e₁`. -/
def pairCollapse5 (e₁ e₂ : InitialVertex 4) (w : InitialVertex 4) : InitialVertex 4 :=
  if w = e₂ then e₁ else w

/-- `W_v(P) = 0` on the codim-1 hyperplane `{f u₁ = f u₂}` means `rename (pairCollapse4 u₁ u₂) (wronskianSub P v) = 0`. -/
def WronskianZeroOnPair (P : MvPolynomial (Vertex 4) K) (u₁ u₂ v : NonTop4) : Prop :=
  rename (pairCollapse4 u₁ u₂) (wronskianSub P v) = 0

/-- Helper: `eval (a ∘ pairCollapse5 e₁ e₂) (lowerA4 k)` when `lower k` avoids `e₂` is just `lowerA4` on `a`. -/
theorem eval_lower_pair_unconstrained [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (e₁ e₂ : InitialVertex 4) (k : Fin 5)
    (hnot : ∀ u : NonTop4, lowerInitSub k u ≠ e₂) :
    ∀ a : InitialData 4 K,
      eval (a ∘ pairCollapse5 e₁ e₂) (lowerA4 (polyFn P) k) = eval a (lowerA4 (polyFn P) k) ∧
      eval (a ∘ pairCollapse5 e₁ e₂) (lowerB4 (polyFn P) k) = eval a (lowerB4 (polyFn P) k) := by
  intro a
  have hcomp : ((a ∘ pairCollapse5 e₁ e₂) ∘ lowerInitSub k) = (a ∘ lowerInitSub k) := by
    funext u; simp [pairCollapse5, hnot u]
  constructor
  · rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename, hcomp]
  · rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename, hcomp]

theorem weight_insertNth_true_lagW3_dIdx (r₁ r₂ : Fin 5) :
    Cube.weight (Fin.insertNth r₁ true (lagW3 (dIdx r₁ r₂))) = 4 := by
  revert r₁ r₂; decide

theorem missCoord_insertNth_true_lagW3_dIdx {r₁ r₂ : Fin 5} (hr : r₁ ≠ r₂) :
    missCoord (Fin.insertNth r₁ true (lagW3 (dIdx r₁ r₂))) = r₂ := by
  revert r₁ r₂ hr; decide

theorem succAbove_dIdx_eq {r₁ r₂ : Fin 5} (hr : r₁ ≠ r₂) :
    r₁.succAbove (dIdx r₁ r₂) = r₂ := by
  revert r₁ r₂ hr; decide

theorem missCoord_insertNth_true_lagW3_eq (r : Fin 5) (s : Fin 4) :
    missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s := by
  revert r s; decide

theorem lagW3Idx_lagW3_eq (s : Fin 4) : lagW3Idx (lagW3 s) = s := by
  revert s; decide

/-- Helper: on ANY `Q₅` collapse `φ`, if `e : InitialVertex 4` does not appear in `φ '' (upper_lt r₁)`
or `φ '' (upper_lt r₂)`, and for every `k ≠ r₂`, `Z_k` is independent of `e` (either `e` is not in
`φ '' (lower k)`, or `W(lower k) = 0` along `e`), AND `Z_{r₂}` depends nontrivially on `e` (while `e`
appears in `upper r₁` ONLY via `Z_{r₂}` — i.e., `Z_k` for `k ≠ r₁, r₂` is independent of `e`!),
then **`wronskianSub P ⟨lagW3 (dIdx r₁ r₂), _⟩`** vanishes at `collapseUpperProf P φ a r₁`! -/
theorem wronskian_zero_at_collapseUpper_of_edgeY5 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {r₁ r₂ : Fin 5} (hr : r₁ ≠ r₂)
    (hφ_e : ∀ w : InitialVertex 4, φ w = edgeY5 r₁ r₂ hr ↔ w = edgeY5 r₁ r₂ hr)
    (hZ1_indep : ∀ (a : InitialData 4 K) (t : K),
      eval (update a (edgeY5 r₁ r₂ hr) t ∘ φ) (lowerB4 (polyFn P) r₁) *
        eval (a ∘ φ) (lowerA4 (polyFn P) r₁) =
      eval (a ∘ φ) (lowerB4 (polyFn P) r₁) *
        eval (update a (edgeY5 r₁ r₂ hr) t ∘ φ) (lowerA4 (polyFn P) r₁))
    (a : InitialData 4 K)
    (hlow_a : ∀ k : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0)
    (hW2 : eval (a ∘ φ ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩) ≠ 0)
    (hAB2_ne : eval (collapseUpperProf P φ a r₂) (topASub P) ≠ 0 ∨
      eval (collapseUpperProf P φ a r₂) (topBSub P) ≠ 0) :
    eval (collapseUpperProf P φ a r₁) (wronskianSub P ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩) = 0 := by
  classical
  set e₀ := edgeY5 r₁ r₂ hr
  have he₀_not_up (r : Fin 5) (hr' : r = r₁ ∨ r = r₂) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4) :
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e₀ := by
    rw [ne_eq, hφ_e]; intro heq
    have h1 : (Fin.insertNth (α := fun _ ↦ Bool) r true u.1) r = true := by simp
    have h2 : e₀.1 r = false := by rcases hr' with rfl | rfl <;> simp [e₀, edgeY5_val]
    exact (by decide : true ≠ false) (h1.symm.trans ((congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq).trans h2))
  have he₀_not_low (k : Fin 5) (hk1 : k ≠ r₁) (hk2 : k ≠ r₂) (u : NonTop4) :
      φ (lowerInitSub k u) ≠ e₀ := by
    rw [ne_eq, hφ_e]; exact edgeY5_not_in_lower hr hk1 hk2 u
  have hupd_comp (t : K) : (update a e₀ t ∘ φ) = update (a ∘ φ) e₀ t := by
    funext w; by_cases hw : w = e₀
    · subst hw; rw [update_self]; dsimp only [Function.comp_apply]
      rw [(hφ_e e₀).mpr rfl, update_self]
    · rw [update_of_ne hw]; dsimp only [Function.comp_apply]
      rw [update_of_ne (fun heq ↦ hw ((hφ_e w).mp heq))]
  -- Since `hW2`, `t ↦ Z_{r₂}(t)` is nonconstant and avoids finite roots of `lowerA4 r₁`, `lowerA4 r₂`!
  have hW2' : eval (fun u : NonTop4 ↦ lower4 (a ∘ φ) r₂ u.1)
      (wronskianSub P ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩) ≠ 0 := by
    have hfn : (fun u : NonTop4 ↦ lower4 (a ∘ φ) r₂ u.1) = (a ∘ φ ∘ lowerInitSub r₂) := by
      funext u
      have hlt := lower4_of_ne_top r₂ u.2
      simp only [Function.comp_apply, lower4, ext0, hlt, ↓reduceDIte, lowerInitSub, lowerInit]
    rwa [hfn]
  obtain ⟨bad2, hbad2⟩ := exists_update_edgeY5_ratio h.multiAffine hr.symm (a ∘ φ) hW2'
  have he_symm : edgeY5 r₂ r₁ hr.symm = e₀ := by
    apply Subtype.ext; funext k; dsimp only [e₀]; rw [edgeY5_val, edgeY5_val]; exact by
      by_cases h1 : k = r₁ <;> by_cases h2 : k = r₂ <;> simp [h1, h2]
  rw [he_symm] at hbad2
  let sub1 : InitialVertex 4 → Polynomial K := fun w ↦ if w = e₀ then Polynomial.X else Polynomial.C (a w)
  let fA1 : Polynomial K := aeval sub1 (rename φ (lowerA4 (polyFn P) r₁))
  let fA2 : Polynomial K := aeval sub1 (rename φ (lowerA4 (polyFn P) r₂))
  let fB2 : Polynomial K := aeval sub1 (rename φ (lowerB4 (polyFn P) r₂))
  let z2_cur : K := -eval (a ∘ φ) (lowerB4 (polyFn P) r₂) / eval (a ∘ φ) (lowerA4 (polyFn P) r₂)
  have hpoly_ev (R : MvPolynomial (InitialVertex 4) K) (t : K) :
      (aeval sub1 R).eval t = eval (update a e₀ t) R := by
    have h1 : (aeval sub1 R).eval t = eval (fun w ↦ (sub1 w).eval t) R := by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [sub1]; by_cases hw : w = e₀
    · subst hw; simp
    · simp [hw, update_of_ne hw]
  have hfA1_ne : fA1 ≠ 0 := fun h0 ↦ hlow_a r₁ (by
    have := congrArg (Polynomial.eval (a e₀)) h0
    rwa [Polynomial.eval_zero, hpoly_ev, update_eq_self, eval_rename] at this)
  have hfA2_ne : fA2 ≠ 0 := fun h0 ↦ hlow_a r₂ (by
    have := congrArg (Polynomial.eval (a e₀)) h0
    rwa [Polynomial.eval_zero, hpoly_ev, update_eq_self, eval_rename] at this)
  let fDiff : Polynomial K := fB2 + Polynomial.C z2_cur * fA2
  have hfDiff_ne : fDiff ≠ 0 := by
    intro h0
    obtain ⟨z1, -, hz1⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
      ({bad2, z2_cur} : Set K).toFinite).nonempty
    obtain ⟨t1, htA1, htr1⟩ := hbad2 z1 (fun heq ↦ hz1 (by simp [heq]))
    have hev := congrArg (Polynomial.eval t1) h0
    dsimp only [fDiff, fB2, fA2] at hev
    rw [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      hpoly_ev, hpoly_ev, eval_rename, eval_rename, hupd_comp] at hev
    have hB1 := (div_eq_iff htA1).mp htr1
    have hmul : (z2_cur - z1) * eval (update (a ∘ φ) e₀ t1) (lowerA4 (polyFn P) r₂) = 0 := by
      linear_combination hev + hB1
    exact hz1 (by simp [(sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right htA1)).symm])
  -- Pick `t` avoiding roots of `fA1`, `fA2`, `fDiff`!
  let badT : Set K := (fA1.roots.toFinset : Set K) ∪ (fA2.roots.toFinset : Set K) ∪ (fDiff.roots.toFinset : Set K)
  have hbadT_fin : badT.Finite := ((Finset.finite_toSet _).union (Finset.finite_toSet _)).union (Finset.finite_toSet _)
  obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbadT_fin).nonempty
  let a' : InitialData 4 K := update a e₀ t
  have hlow_a' (k : Fin 5) : eval (a' ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := by
    by_cases hk1 : k = r₁
    · subst hk1; intro h0
      have h1 : fA1.eval t = 0 := by dsimp only [fA1]; rw [hpoly_ev, eval_rename]; exact h0
      exact ht (Set.mem_union_left _ (Set.mem_union_left _
        (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfA1_ne).mpr h1)))))
    · by_cases hk2 : k = r₂
      · subst hk2; intro h0
        have h1 : fA2.eval t = 0 := by dsimp only [fA2]; rw [hpoly_ev, eval_rename]; exact h0
        exact ht (Set.mem_union_left _ (Set.mem_union_right _
          (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfA2_ne).mpr h1)))))
      · have hcomp : ((a' ∘ φ) ∘ lowerInitSub k) = ((a ∘ φ) ∘ lowerInitSub k) := by
          funext u; dsimp only [Function.comp_apply, a']; exact update_of_ne (he₀_not_low k hk1 hk2 u) _ _
        rw [lowerA4_eq_rename_topASub h.multiAffine, eval_rename, hcomp, ← eval_rename,
          ← lowerA4_eq_rename_topASub h.multiAffine]
        exact hlow_a k
  -- By `crossPoly4 = 0`, `A(upper r₁) * B(upper r₂) = B(upper r₁) * A(upper r₂)` at BOTH `a` and `a'`!
  have hcross_at (b : InitialData 4 K) (hb : ∀ k : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
      eval (collapseUpperProf P φ b r₁) (topASub P) * eval (collapseUpperProf P φ b r₂) (topBSub P) =
      eval (collapseUpperProf P φ b r₁) (topBSub P) * eval (collapseUpperProf P φ b r₂) (topASub P) := by
    have hc0 : eval (b ∘ φ) (crossPoly4 (polyFn P) r₁ r₂) = 0 := by
      rw [crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent r₁ r₂, map_zero]
    rw [crossPoly4, map_sub, map_mul, map_mul,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₁ (fun k _ ↦ hb k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₂ (fun k _ ↦ hb k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₁ (fun k _ ↦ hb k),
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₂ (fun k _ ↦ hb k)] at hc0
    have hprod_ne : (∏ k ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) k)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k)
    have hmul : ((∏ k ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) k))) *
        (eval (collapseUpperProf P φ b r₁) (topASub P) * eval (collapseUpperProf P φ b r₂) (topBSub P) -
         eval (collapseUpperProf P φ b r₁) (topBSub P) * eval (collapseUpperProf P φ b r₂) (topASub P)) = 0 := by
      have hpeq (r : Fin 5) : (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then (b ∘ φ) ⟨Fin.insertNth r true v.1, hw⟩
          else -eval (b ∘ φ) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) /
                eval (b ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) =
          collapseUpperProf P φ b r := rfl
      rw [hpeq r₁, hpeq r₂] at hc0
      linear_combination -hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hprod_ne)
  -- `collapseUpperProf P φ a' r₂ = collapseUpperProf P φ a r₂` (100% independent of `e₀`!)
  have hup2_eq : collapseUpperProf P φ a' r₂ = collapseUpperProf P φ a r₂ := by
    funext u; dsimp only [collapseUpperProf]
    split_ifs with hw
    · exact update_of_ne (he₀_not_up r₂ (Or.inr rfl) u hw) _ _
    · set k := missCoord (Fin.insertNth r₂ true u.1)
      have hk2 : k ≠ r₂ := by
        have hw3 : Cube.weight u.1 = 3 := by
          have h1 := weight_insertNth_true' r₂ u.1
          have hle := Cube.CountingCompletion.weight_le u.1
          have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        dsimp only [k]; rw [missCoord_insertNth_true_wt3' r₂ u.1 hw3]; exact Fin.succAbove_ne r₂ _
      by_cases hk1 : k = r₁
      · rw [hk1]
        have hind := hZ1_indep a t
        rw [div_eq_div_iff (hlow_a' r₁) (hlow_a r₁)]; linear_combination -hind
      · have hcomp : ((a' ∘ φ) ∘ lowerInitSub k) = ((a ∘ φ) ∘ lowerInitSub k) := by
          funext w; dsimp only [Function.comp_apply, a']; exact update_of_ne (he₀_not_low k hk1 hk2 w) _ _
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, eval_rename, eval_rename, hcomp]
  -- `collapseUpperProf P φ a' r₁ = update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), _⟩ z2'`!
  let z2' : K := -eval (a' ∘ φ) (lowerB4 (polyFn P) r₂) / eval (a' ∘ φ) (lowerA4 (polyFn P) r₂)
  have hz2'_ne : z2' ≠ z2_cur := by
    intro heq
    have hfd : fDiff.eval t = 0 := by
      dsimp only [fDiff, fB2, fA2]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hpoly_ev, hpoly_ev, eval_rename, eval_rename]
      have h1 := (div_eq_iff (hlow_a' r₂)).mp heq
      linear_combination -h1
    exact ht (Set.mem_union_right _
      (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hfDiff_ne).mpr hfd))))
  have hnotlt_slot : ¬ Cube.weight (Fin.insertNth r₁ true (lagW3 (dIdx r₁ r₂))) < 4 := by
    have := weight_insertNth_true_lagW3_dIdx r₁ r₂; omega
  have hmiss_slot : missCoord (Fin.insertNth r₁ true (lagW3 (dIdx r₁ r₂))) = r₂ :=
    missCoord_insertNth_true_lagW3_dIdx hr
  have hup1_eq : collapseUpperProf P φ a' r₁ =
      update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2' := by
    funext u
    by_cases hu : u = ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩
    · subst hu; rw [update_self]; dsimp only [collapseUpperProf]; rw [dite_eq_right hnotlt_slot, hmiss_slot]
    · rw [update_of_ne hu]; dsimp only [collapseUpperProf]; split_ifs with hw
      · exact update_of_ne (he₀_not_up r₁ (Or.inl rfl) u hw) _ _
      · have hw3 : Cube.weight u.1 = 3 := by
          have h1 := weight_insertNth_true' r₁ u.1
          have hle := Cube.CountingCompletion.weight_le u.1
          have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
          omega
        have hmiss := missCoord_insertNth_true_wt3' r₁ u.1 hw3
        have hk1 : missCoord (Fin.insertNth r₁ true u.1) ≠ r₁ := by rw [hmiss]; exact Fin.succAbove_ne r₁ _
        have hk2 : missCoord (Fin.insertNth r₁ true u.1) ≠ r₂ := by
          intro h2
          have hsr : r₁.succAbove (dIdx r₁ r₂) = r₂ := succAbove_dIdx_eq hr
          have hidx := Fin.succAbove_right_injective ((hmiss.symm.trans h2).trans hsr.symm)
          exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
        set k := missCoord (Fin.insertNth r₁ true u.1)
        have hcomp : ((a' ∘ φ) ∘ lowerInitSub k) = ((a ∘ φ) ∘ lowerInitSub k) := by
          funext w; dsimp only [Function.comp_apply, a']; exact update_of_ne (he₀_not_low k hk1 hk2 w) _ _
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, eval_rename, eval_rename, hcomp]
  have hca := hcross_at a hlow_a
  have hca' := hcross_at a' hlow_a'
  rw [hup2_eq, hup1_eq] at hca'
  have hAB1_eq : eval (collapseUpperProf P φ a r₁) (topASub P) *
        eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topBSub P) =
      eval (collapseUpperProf P φ a r₁) (topBSub P) *
        eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topASub P) := by
    rcases hAB2_ne with hA2 | hB2
    · have hmul : eval (collapseUpperProf P φ a r₂) (topASub P) *
          (eval (collapseUpperProf P φ a r₁) (topASub P) *
            eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topBSub P) -
           eval (collapseUpperProf P φ a r₁) (topBSub P) *
            eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topASub P)) = 0 := by
        linear_combination
          -eval (collapseUpperProf P φ a r₁) (topASub P) * hca' +
          eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topASub P) * hca
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA2)
    · have hmul : eval (collapseUpperProf P φ a r₂) (topBSub P) *
          (eval (collapseUpperProf P φ a r₁) (topASub P) *
            eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topBSub P) -
           eval (collapseUpperProf P φ a r₁) (topBSub P) *
            eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topASub P)) = 0 := by
        linear_combination
          -eval (collapseUpperProf P φ a r₁) (topBSub P) * hca' +
          eval (update (collapseUpperProf P φ a r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ z2') (topBSub P) * hca
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB2)
  have hAdeg : (topASub P).degreeOf ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) _
  have hBdeg : (topBSub P).degreeOf ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ ≤ 1 :=
    degreeOf_restrictNonTop_le h.multiAffine _
  have hA_upd := eval_update_of_degreeOf_le_one hAdeg (collapseUpperProf P φ a r₁) z2'
  have hA_self := eval_update_of_degreeOf_le_one hAdeg (collapseUpperProf P φ a r₁)
    (collapseUpperProf P φ a r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩)
  rw [update_eq_self] at hA_self
  have hB_upd := eval_update_of_degreeOf_le_one hBdeg (collapseUpperProf P φ a r₁) z2'
  have hB_self := eval_update_of_degreeOf_le_one hBdeg (collapseUpperProf P φ a r₁)
    (collapseUpperProf P φ a r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩)
  rw [update_eq_self] at hB_self
  have hcur : collapseUpperProf P φ a r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ = z2_cur := by
    dsimp only [collapseUpperProf, z2_cur]; rw [dite_eq_right hnotlt_slot, hmiss_slot]
  have hW_mul : (z2' - z2_cur) * eval (collapseUpperProf P φ a r₁)
      (wronskianSub P ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩) = 0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul]
    rw [hcur] at hA_self hB_self
    linear_combination -hAB1_eq +
      eval (collapseUpperProf P φ a r₁) (topASub P) * (hB_upd - hB_self) -
      eval (collapseUpperProf P φ a r₁) (topBSub P) * (hA_upd - hA_self)
  exact (mul_eq_zero.mp hW_mul).resolve_left (sub_ne_zero.mpr hz2'_ne)

/-- Companion helper: if `e₀` appears ONLY in `upper r₁` at ONE single `< 4`-weight vertex `u₀`
(not in any other vertex of `upper r₁`, not in `upper r₂`, and ALL FIVE `Z_k` are independent of `e₀`),
then `wronskianSub P u₀` vanishes at `collapseUpperProf P φ a r₁`! -/
theorem wronskian_zero_at_collapseUpper_of_private_lt [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {r₁ r₂ : Fin 5} (e₀ : InitialVertex 4) (u₀ : NonTop4)
    (hu₀_lt : Cube.weight (Fin.insertNth r₁ true u₀.1) < 4)
    (hφ_u₀ : φ ⟨Fin.insertNth r₁ true u₀.1, hu₀_lt⟩ = e₀)
    (hφ_up1_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      u ≠ u₀ → φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ e₀)
    (hφ_up2_ne : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₂ true u.1) < 4),
      φ ⟨Fin.insertNth r₂ true u.1, hw⟩ ≠ e₀)
    (hZ_indep : ∀ (k : Fin 5) (a : InitialData 4 K) (t : K),
      eval (update a e₀ t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a e₀ t ∘ φ) (lowerA4 (polyFn P) k))
    (a : InitialData 4 K)
    (hlow_a : ∀ k : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0)
    (hAB2_ne : eval (collapseUpperProf P φ a r₂) (topASub P) ≠ 0 ∨
      eval (collapseUpperProf P φ a r₂) (topBSub P) ≠ 0) :
    eval (collapseUpperProf P φ a r₁) (wronskianSub P u₀) = 0 := by
  classical
  let sub1 : InitialVertex 4 → Polynomial K := fun w ↦ if w = e₀ then Polynomial.X else Polynomial.C (a w)
  let fAk (k : Fin 5) : Polynomial K := aeval sub1 (rename φ (lowerA4 (polyFn P) k))
  have hpoly_ev (R : MvPolynomial (InitialVertex 4) K) (t : K) :
      (aeval sub1 R).eval t = eval (update a e₀ t) R := by
    have h1 : (aeval sub1 R).eval t = eval (fun w ↦ (sub1 w).eval t) R := by
      induction R using MvPolynomial.induction_on with
      | C c => simp
      | add p q ihp ihq => simp [ihp, ihq]
      | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
    rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [sub1]; by_cases hw : w = e₀
    · subst hw; simp
    · simp [hw, update_of_ne hw]
  have hfAk_ne (k : Fin 5) : fAk k ≠ 0 := fun h0 ↦ hlow_a k (by
    have := congrArg (Polynomial.eval (a e₀)) h0
    rwa [Polynomial.eval_zero, hpoly_ev, update_eq_self, eval_rename] at this)
  let badT : Set K := ({a e₀} : Set K) ∪ ⋃ k : Fin 5, ((fAk k).roots.toFinset : Set K)
  have hbadT_fin : badT.Finite :=
    (Set.finite_singleton _).union (Set.finite_iUnion fun _ ↦ Finset.finite_toSet _)
  obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hbadT_fin).nonempty
  have ht_ne : t ≠ a e₀ := fun heq ↦ ht (Set.mem_union_left _ heq)
  let a' : InitialData 4 K := update a e₀ t
  have hlow_a' (k : Fin 5) : eval (a' ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := fun h0 ↦ by
    have h1 : (fAk k).eval t = 0 := by dsimp only [fAk]; rw [hpoly_ev, eval_rename]; exact h0
    exact ht (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨k,
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hfAk_ne k)).mpr h1))⟩))
  have hZ_eq (k : Fin 5) :
      -eval (a' ∘ φ) (lowerB4 (polyFn P) k) / eval (a' ∘ φ) (lowerA4 (polyFn P) k) =
      -eval (a ∘ φ) (lowerB4 (polyFn P) k) / eval (a ∘ φ) (lowerA4 (polyFn P) k) := by
    rw [div_eq_div_iff (hlow_a' k) (hlow_a k)]; linear_combination -(hZ_indep k a t)
  have hcross_at (b : InitialData 4 K) (hb : ∀ k : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
      eval (collapseUpperProf P φ b r₁) (topASub P) * eval (collapseUpperProf P φ b r₂) (topBSub P) =
      eval (collapseUpperProf P φ b r₁) (topBSub P) * eval (collapseUpperProf P φ b r₂) (topASub P) := by
    have hc0 : eval (b ∘ φ) (crossPoly4 (polyFn P) r₁ r₂) = 0 := by
      rw [crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent r₁ r₂, map_zero]
    rw [crossPoly4, map_sub, map_mul, map_mul,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₁ (fun k _ ↦ hb k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₂ (fun k _ ↦ hb k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₁ (fun k _ ↦ hb k),
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine (b ∘ φ) r₂ (fun k _ ↦ hb k)] at hc0
    have hprod_ne : (∏ k ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) k)) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k) (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hb k)
    have hmul : ((∏ k ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) k))) *
        (eval (collapseUpperProf P φ b r₁) (topASub P) * eval (collapseUpperProf P φ b r₂) (topBSub P) -
         eval (collapseUpperProf P φ b r₁) (topBSub P) * eval (collapseUpperProf P φ b r₂) (topASub P)) = 0 := by
      have hpeq (r : Fin 5) : (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then (b ∘ φ) ⟨Fin.insertNth r true v.1, hw⟩
          else -eval (b ∘ φ) (lowerB4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) /
                eval (b ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) =
          collapseUpperProf P φ b r := rfl
      rw [hpeq r₁, hpeq r₂] at hc0
      linear_combination -hc0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hprod_ne)
  have hup2_eq : collapseUpperProf P φ a' r₂ = collapseUpperProf P φ a r₂ := by
    funext u; dsimp only [collapseUpperProf]
    split_ifs with hw
    · exact update_of_ne (hφ_up2_ne u hw) _ _
    · exact hZ_eq _
  have hup1_eq : collapseUpperProf P φ a' r₁ = update (collapseUpperProf P φ a r₁) u₀ t := by
    funext u
    by_cases hu : u = u₀
    · subst hu; rw [update_self]; dsimp only [collapseUpperProf]
      rw [dite_eq_left hu₀_lt, hφ_u₀]; simp [a']
    · rw [update_of_ne hu]; dsimp only [collapseUpperProf]; split_ifs with hw
      · exact update_of_ne (hφ_up1_ne u hw hu) _ _
      · exact hZ_eq _
  have hca := hcross_at a hlow_a
  have hca' := hcross_at a' hlow_a'
  rw [hup2_eq, hup1_eq] at hca'
  have hAB1_eq : eval (collapseUpperProf P φ a r₁) (topASub P) *
        eval (update (collapseUpperProf P φ a r₁) u₀ t) (topBSub P) =
      eval (collapseUpperProf P φ a r₁) (topBSub P) *
        eval (update (collapseUpperProf P φ a r₁) u₀ t) (topASub P) := by
    rcases hAB2_ne with hA2 | hB2
    · have hmul : eval (collapseUpperProf P φ a r₂) (topASub P) *
          (eval (collapseUpperProf P φ a r₁) (topASub P) *
            eval (update (collapseUpperProf P φ a r₁) u₀ t) (topBSub P) -
           eval (collapseUpperProf P φ a r₁) (topBSub P) *
            eval (update (collapseUpperProf P φ a r₁) u₀ t) (topASub P)) = 0 := by
        linear_combination
          -eval (collapseUpperProf P φ a r₁) (topASub P) * hca' +
          eval (update (collapseUpperProf P φ a r₁) u₀ t) (topASub P) * hca
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hA2)
    · have hmul : eval (collapseUpperProf P φ a r₂) (topBSub P) *
          (eval (collapseUpperProf P φ a r₁) (topASub P) *
            eval (update (collapseUpperProf P φ a r₁) u₀ t) (topBSub P) -
           eval (collapseUpperProf P φ a r₁) (topBSub P) *
            eval (update (collapseUpperProf P φ a r₁) u₀ t) (topASub P)) = 0 := by
        linear_combination
          -eval (collapseUpperProf P φ a r₁) (topBSub P) * hca' +
          eval (update (collapseUpperProf P φ a r₁) u₀ t) (topBSub P) * hca
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hB2)
  have hAdeg : (topASub P).degreeOf u₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) _
  have hBdeg : (topBSub P).degreeOf u₀ ≤ 1 :=
    degreeOf_restrictNonTop_le h.multiAffine _
  have hA_upd := eval_update_of_degreeOf_le_one hAdeg (collapseUpperProf P φ a r₁) t
  have hA_self := eval_update_of_degreeOf_le_one hAdeg (collapseUpperProf P φ a r₁) (collapseUpperProf P φ a r₁ u₀)
  rw [update_eq_self] at hA_self
  have hB_upd := eval_update_of_degreeOf_le_one hBdeg (collapseUpperProf P φ a r₁) t
  have hB_self := eval_update_of_degreeOf_le_one hBdeg (collapseUpperProf P φ a r₁) (collapseUpperProf P φ a r₁ u₀)
  rw [update_eq_self] at hB_self
  have hcur : collapseUpperProf P φ a r₁ u₀ = a e₀ := by
    dsimp only [collapseUpperProf]; rw [dite_eq_left hu₀_lt, hφ_u₀]
  have hW_mul : (t - a e₀) * eval (collapseUpperProf P φ a r₁) (wronskianSub P u₀) = 0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul]
    rw [hcur] at hA_self hB_self
    linear_combination -hAB1_eq +
      eval (collapseUpperProf P φ a r₁) (topASub P) * (hB_upd - hB_self) -
      eval (collapseUpperProf P φ a r₁) (topBSub P) * (hA_upd - hA_self)
  exact (mul_eq_zero.mp hW_mul).resolve_left (sub_ne_zero.mpr ht_ne)

/-- General cleared upper polynomial for any `φ : InitialVertex 4 → InitialVertex 4` and multiaffine `R`. -/
def clearedCollapseUpper (P : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4)
    (r : Fin 5) (R : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ d ∈ R.support, C (R.coeff d) *
    ∏ v : NonTop4,
      if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then
        X (φ ⟨Fin.insertNth r true v.1, hw⟩) ^ d v
      else
        let k := missCoord (Fin.insertNth r true v.1)
        if d v = 0 then rename φ (lowerA4 (polyFn P) k)
        else -rename φ (lowerB4 (polyFn P) k)

theorem eval_clearedCollapseUpper_erase {P : MvPolynomial (Vertex 4) K}
    (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (R : MvPolynomial NonTop4 K)
    (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1) (a : InitialData 4 K)
    (hlow_nz : ∀ k : Fin 5, k ≠ r → eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedCollapseUpper P φ r R) =
      (∏ k ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) k)) *
        eval (collapseUpperProf P φ a r) R := by
  have hprod_bij : (∏ k ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) k)) =
      ∏ v : NonTop4, if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
        else eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4)]
    have h1 : ∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ Cube.weight (Fin.insertNth r true v.1) < 4),
        (if Cube.weight (Fin.insertNth r true v.1) < 4 then (1 : K)
          else eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth r true v.1)))) = 1 :=
      Finset.prod_eq_one fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
    rw [h1, one_mul]
    have hstep1 : (∏ k ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) k)) =
        ∏ s : Fin 4, eval (a ∘ φ) (lowerA4 (polyFn P) (r.succAbove s)) := by
      symm
      refine Finset.prod_bij (fun (s : Fin 4) _ ↦ r.succAbove s)
        (fun s _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne r s, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) ?_ (fun _ _ ↦ rfl)
      intro k hk; obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1
      exact ⟨s, Finset.mem_univ s, rfl⟩
    rw [hstep1]
    refine Finset.prod_bij (fun (s : Fin 4) _ ↦ ⟨lagW3 s, lagW3_ne_top4V s⟩) ?_ ?_ ?_ ?_
    · intro s _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only; have hwt := weight_insertNth_true' r (lagW3 s); have := weight_lagW3 s; omega
    · intro s1 _ s2 _ heq
      exact (by decide : ∀ a b : Fin 4, lagW3 a = lagW3 b → a = b) s1 s2 (congrArg Subtype.val heq)
    · intro v hv
      have hge : ¬ Cube.weight (Fin.insertNth r true v.1) < 4 := (Finset.mem_filter.mp hv).2
      have hw3 : Cube.weight v.1 = 3 := by
        have h1' := weight_insertNth_true' r v.1
        have hle := Cube.CountingCompletion.weight_le v.1
        have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
        omega
      exact ⟨lagW3Idx v.1, Finset.mem_univ _, Subtype.ext (lagW3_lagW3Idx' v.1 hw3)⟩
    · intro s _
      dsimp only; have hwt := weight_insertNth_true' r (lagW3 s); have := weight_lagW3 s
      have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 s)) < 4 := by omega
      rw [ite_eq_right hnotlt]
      have hmiss : missCoord (Fin.insertNth r true (lagW3 s)) = r.succAbove s :=
        missCoord_insertNth_true_lagW3_eq r s
      rw [hmiss]
  dsimp only [clearedCollapseUpper]
  rw [map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, eval_C, map_prod, eval_monomial, mul_left_comm, hprod_bij,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hdv : d v ≤ 1 := (monomial_le_degreeOf v hd).trans (hR v)
  by_cases hw : Cube.weight (Fin.insertNth r true v.1) < 4
  · simp only [hw, ↓reduceDIte, ↓reduceIte, one_mul, map_pow, eval_X, collapseUpperProf]
  · simp only [hw, ↓reduceDIte, ↓reduceIte, collapseUpperProf]
    interval_cases hdve : d v
    · simp [eval_rename]
    · simp only [pow_one, Nat.reduceEqDiff, ↓reduceIte, map_neg, eval_rename]
      have hw3 : Cube.weight v.1 = 3 := by
        have h1' := weight_insertNth_true' r v.1
        have hle := Cube.CountingCompletion.weight_le v.1
        have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
        omega
      have hne_r : missCoord (Fin.insertNth r true v.1) ≠ r := by
        rw [missCoord_insertNth_true_wt3' r v.1 hw3]; exact Fin.succAbove_ne r _
      exact (mul_div_cancel₀ _ (hlow_nz _ hne_r)).symm

theorem eval_clearedCollapseUpper {P : MvPolynomial (Vertex 4) K}
    (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (R : MvPolynomial NonTop4 K)
    (hR : ∀ v : NonTop4, R.degreeOf v ≤ 1) (a : InitialData 4 K)
    (hlow_nz : ∀ k : Fin 5, eval (a ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) :
    eval a (clearedCollapseUpper P φ r R) =
      (∏ k ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) k)) *
        eval (collapseUpperProf P φ a r) R :=
  eval_clearedCollapseUpper_erase φ r R hR a fun k _ ↦ hlow_nz k

/-- Helper: `wronskianSub P v = 0` on `pairCollapse4 u₁ u₂` implies `B/A` on `pairCollapse4 u₁ u₂` is
independent of `v` (for any `v ≠ u₁, v ≠ u₂`!). -/
theorem pair_indep_of_wronskianZeroOnPair {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ v : NonTop4} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂)
    (hW0 : WronskianZeroOnPair P u₁ u₂ v) :
    ∀ (f : NonTop4 → K) (t : K),
      eval (update f v t ∘ pairCollapse4 u₁ u₂) (topBSub P) * eval (f ∘ pairCollapse4 u₁ u₂) (topASub P) =
      eval (f ∘ pairCollapse4 u₁ u₂) (topBSub P) * eval (update f v t ∘ pairCollapse4 u₁ u₂) (topASub P) := by
  intro f t
  have hAdeg : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
  have hBdeg : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  have hcomp : (update f v t ∘ pairCollapse4 u₁ u₂) = update (f ∘ pairCollapse4 u₁ u₂) v t := by
    funext w; dsimp only [Function.comp_apply, pairCollapse4]
    by_cases hw : w = v
    · subst hw; rw [ite_eq_right hv2, update_self, update_self]
    · rw [update_of_ne hw]
      split_ifs with hw2
      · simp [pairCollapse4, hw2, update_of_ne hv1.symm]
      · simp [pairCollapse4, hw2, update_of_ne hw]
  rw [hcomp]
  have hA1 := eval_update_of_degreeOf_le_one hAdeg (f ∘ pairCollapse4 u₁ u₂) t
  have hA0 := eval_update_of_degreeOf_le_one hAdeg (f ∘ pairCollapse4 u₁ u₂) ((f ∘ pairCollapse4 u₁ u₂) v)
  rw [update_eq_self] at hA0
  have hB1 := eval_update_of_degreeOf_le_one hBdeg (f ∘ pairCollapse4 u₁ u₂) t
  have hB0 := eval_update_of_degreeOf_le_one hBdeg (f ∘ pairCollapse4 u₁ u₂) ((f ∘ pairCollapse4 u₁ u₂) v)
  rw [update_eq_self] at hB0
  have hev := congrArg (MvPolynomial.eval f) hW0
  rw [map_zero, eval_rename, wronskianSub, map_sub, map_mul, map_mul] at hev
  linear_combination -(t - (f ∘ pairCollapse4 u₁ u₂) v) * hev +
    eval (f ∘ pairCollapse4 u₁ u₂) (topASub P) * (hB1 - hB0) -
    eval (f ∘ pairCollapse4 u₁ u₂) (topBSub P) * (hA1 - hA0)

/-! ## 4. Resultant Identity, 3-Variable Triangular Sweep, and Pair-Hyperplane Helpers -/

/-- `wronskianSub P u` is independent of the coordinate `u`! -/
theorem eval_update_wronskianSub_self {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (u : NonTop4) (g : NonTop4 → K) (c : K) :
    eval (update g u c) (wronskianSub P u) = eval g (wronskianSub P u) := by
  have hAdeg : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)) u
  have hBdeg : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hA1 := eval_update_of_degreeOf_le_one hAdeg g c
  have hA0 := eval_update_of_degreeOf_le_one hAdeg g (g u)
  rw [update_eq_self] at hA0
  have hB1 := eval_update_of_degreeOf_le_one hBdeg g c
  have hB0 := eval_update_of_degreeOf_le_one hBdeg g (g u)
  rw [update_eq_self] at hB0
  have hpdA : eval (update g u c) (pderiv u (topASub P)) = eval g (pderiv u (topASub P)) :=
    eval_congr_vars fun v hv ↦ by
      have hne : v ≠ u := fun heq ↦ notMem_vars_pderiv_of_degreeOf_le_one hAdeg (heq ▸ hv)
      exact update_of_ne hne c g
  have hpdB : eval (update g u c) (pderiv u (topBSub P)) = eval g (pderiv u (topBSub P)) :=
    eval_congr_vars fun v hv ↦ by
      have hne : v ≠ u := fun heq ↦ notMem_vars_pderiv_of_degreeOf_le_one hBdeg (heq ▸ hv)
      exact update_of_ne hne c g
  rw [wronskianSub, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, hpdA, hpdB]
  linear_combination eval g (pderiv u (topASub P)) * (hB1 - hB0) -
    eval g (pderiv u (topBSub P)) * (hA1 - hA0)

/-- 2-line multiaffine resultant identity: if `topASub P` and `topBSub P` share a common root `c`
in coordinate `u` at `g`, then `eval g (wronskianSub P u) = 0`! -/
theorem eval_wronskianSub_eq_zero_of_common_root {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (u : NonTop4) (g : NonTop4 → K) (c : K)
    (hA0 : eval (update g u c) (topASub P) = 0)
    (hB0 : eval (update g u c) (topBSub P) = 0) :
    eval g (wronskianSub P u) = 0 := by
  rw [← eval_update_wronskianSub_self hMA u g c, wronskianSub, map_sub, map_mul, map_mul,
    hA0, hB0, mul_zero, zero_mul, sub_self]

/-- On any pair-collapse `{f u₁ = f u₂}` (`u₁ ≠ u₂`), `topASub P` and `topBSub P` CANNOT both vanish! -/
theorem not_topABSub_both_zero_on_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {u₁ u₂ : NonTop4} (hne : u₁ ≠ u₂) :
    rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0 ∨ rename (pairCollapse4 u₁ u₂) (topBSub P) ≠ 0 := by
  by_contra hboth
  push_neg at hboth
  have hW0 : wronskianSub P u₁ = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
    have hcomp : update g u₁ (g u₂) = update g u₁ (g u₂) ∘ pairCollapse4 u₁ u₂ := by
      funext v; dsimp only [Function.comp_apply, pairCollapse4]
      by_cases hv : v = u₂
      · subst hv; simp [update_of_ne hne.symm]
      · simp [hv]
    have hA0 : eval (update g u₁ (g u₂)) (topASub P) = 0 := by
      rw [hcomp, ← eval_rename, hboth.1, map_zero]
    have hB0 : eval (update g u₁ (g u₂)) (topBSub P) = 0 := by
      rw [hcomp, ← eval_rename, hboth.2, map_zero]
    exact eval_wronskianSub_eq_zero_of_common_root h.multiAffine u₁ g (g u₂) hA0 hB0
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine u₁ hW0

/-- If `topASub P` vanishes on `pairCollapse4 u₁ u₂`, then `WronskianZeroOnPair P u₁ u₂ v` holds
automatically for every `v ∉ {u₁, u₂}`! -/
theorem wronskianZeroOnPair_of_topA_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ v : NonTop4} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂)
    (hA0 : rename (pairCollapse4 u₁ u₂) (topASub P) = 0) :
    WronskianZeroOnPair P u₁ u₂ v := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun f _ ↦ ?_
  rw [eval_rename]
  have hAdeg : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hA_at (t : K) : eval (update (f ∘ pairCollapse4 u₁ u₂) v t) (topASub P) = 0 := by
    have hcomp : update (f ∘ pairCollapse4 u₁ u₂) v t = update f v t ∘ pairCollapse4 u₁ u₂ := by
      funext w; dsimp only [Function.comp_apply, pairCollapse4]
      by_cases hw : w = v
      · subst hw; rw [update_self, ite_eq_right hv2, update_self]
      · rw [update_of_ne hw]; split_ifs with hw2
        · simp [pairCollapse4, hw2, update_of_ne hv1.symm]
        · simp [pairCollapse4, hw2, update_of_ne hw]
    rw [hcomp, ← eval_rename, hA0, map_zero]
  have h0 := hA_at 0
  have h1 := hA_at 1
  have hlin := eval_update_of_degreeOf_le_one hAdeg (f ∘ pairCollapse4 u₁ u₂) 1
  rw [h0, h1, one_mul, add_zero] at hlin
  have hAs : eval (f ∘ pairCollapse4 u₁ u₂) (topASub P) = 0 := by
    rw [← eval_rename, hA0, map_zero]
  rw [wronskianSub, map_sub, map_mul, map_mul, hAs, ← hlin, zero_mul, zero_mul, sub_self]

/-- `invertPoly` preserves `WronskianZeroOnPair P u₁ u₂ v` (for `v ∉ {u₁, u₂}`) and swaps
`topASub ↔ topBSub` on `pairCollapse4 u₁ u₂`! -/
theorem wronskianZeroOnPair_invertPoly_iff [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ v : NonTop4} (hv1 : v ≠ u₁) (hv2 : v ≠ u₂) :
    WronskianZeroOnPair (invertPoly P) u₁ u₂ v ↔ WronskianZeroOnPair P u₁ u₂ v := by
  have hfwd : ∀ R : MvPolynomial (Vertex 4) K, IsMultiAffine R →
      WronskianZeroOnPair R u₁ u₂ v → WronskianZeroOnPair (invertPoly R) u₁ u₂ v := by
    intro R hR hW
    have hprod_ne : (∏ w : NonTop4, (X w : MvPolynomial NonTop4 K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hf
    have hfnz : ∀ w : NonTop4, f w ≠ 0 := fun w ↦ by simpa using hf w (Finset.mem_univ w)
    have hgnz : ∀ w : NonTop4, (f ∘ pairCollapse4 u₁ u₂) w ≠ 0 := fun w ↦ hfnz _
    obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
      ({0, (f ∘ pairCollapse4 u₁ u₂) v} : Set K).toFinite).nonempty
    have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
    have ht_ne : t ≠ (f ∘ pairCollapse4 u₁ u₂) v := fun heq ↦ ht (by simp [heq])
    have hupd_nz : ∀ w : NonTop4, update (f ∘ pairCollapse4 u₁ u₂) v t w ≠ 0 := fun w ↦ by
      by_cases hw : w = v
      · subst hw; simpa using ht0
      · rw [update_of_ne hw]; exact hgnz w
    have hQMA := isMultiAffine_invertPoly R
    have hQAdeg : (topASub (invertPoly R)).degreeOf v ≤ 1 :=
      degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w _).trans (hQMA w)) v
    have hQBdeg : (topBSub (invertPoly R)).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hQMA v
    have hinv0 := eval_topABSub_invertPoly hR (f ∘ pairCollapse4 u₁ u₂) hgnz
    have hinv1 := eval_topABSub_invertPoly hR (update (f ∘ pairCollapse4 u₁ u₂) v t) hupd_nz
    have hupd_inv : (fun w ↦ (update (f ∘ pairCollapse4 u₁ u₂) v t w)⁻¹) =
        update (fun w ↦ (f w)⁻¹) v t⁻¹ ∘ pairCollapse4 u₁ u₂ := by
      funext w; dsimp only [Function.comp_apply, pairCollapse4]
      by_cases hw : w = v
      · subst hw; rw [update_self, ite_eq_right hv2, update_self]
      · rw [update_of_ne hw]; split_ifs with hw2
        · simp [pairCollapse4, hw2, update_of_ne hv1.symm]
        · simp [pairCollapse4, hw2, update_of_ne hw]
    have hinv_comp : (fun w ↦ ((f ∘ pairCollapse4 u₁ u₂) w)⁻¹) =
        (fun w ↦ (f w)⁻¹) ∘ pairCollapse4 u₁ u₂ := rfl
    have hprop := pair_indep_of_wronskianZeroOnPair hR hv1 hv2 hW (fun w ↦ (f w)⁻¹) t⁻¹
    have hAB_eq : eval (update (f ∘ pairCollapse4 u₁ u₂) v t) (topBSub (invertPoly R)) *
          eval (f ∘ pairCollapse4 u₁ u₂) (topASub (invertPoly R)) =
        eval (f ∘ pairCollapse4 u₁ u₂) (topBSub (invertPoly R)) *
          eval (update (f ∘ pairCollapse4 u₁ u₂) v t) (topASub (invertPoly R)) := by
      rw [hinv1.2, hinv0.1, hinv0.2, hinv1.1, hupd_inv, hinv_comp]
      linear_combination -((∏ w : NonTop4, update (f ∘ pairCollapse4 u₁ u₂) v t w) *
        (∏ w : NonTop4, (f ∘ pairCollapse4 u₁ u₂) w)) * hprop
    have hA1 := eval_update_of_degreeOf_le_one hQAdeg (f ∘ pairCollapse4 u₁ u₂) t
    have hA0 := eval_update_of_degreeOf_le_one hQAdeg (f ∘ pairCollapse4 u₁ u₂) ((f ∘ pairCollapse4 u₁ u₂) v)
    rw [update_eq_self] at hA0
    have hB1 := eval_update_of_degreeOf_le_one hQBdeg (f ∘ pairCollapse4 u₁ u₂) t
    have hB0 := eval_update_of_degreeOf_le_one hQBdeg (f ∘ pairCollapse4 u₁ u₂) ((f ∘ pairCollapse4 u₁ u₂) v)
    rw [update_eq_self] at hB0
    have hmul : (t - (f ∘ pairCollapse4 u₁ u₂) v) *
        eval (f ∘ pairCollapse4 u₁ u₂) (wronskianSub (invertPoly R) v) = 0 := by
      rw [wronskianSub, map_sub, map_mul, map_mul]
      linear_combination -hAB_eq +
        eval (f ∘ pairCollapse4 u₁ u₂) (topASub (invertPoly R)) * (hB1 - hB0) -
        eval (f ∘ pairCollapse4 u₁ u₂) (topBSub (invertPoly R)) * (hA1 - hA0)
    rw [eval_rename]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht_ne)
  exact ⟨fun h ↦ by rw [← invertPoly_involutive hMA]; exact hfwd _ (isMultiAffine_invertPoly P) h,
         hfwd P hMA⟩

theorem rename_pairCollapse4_topASub_invertPoly_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u₁ u₂ : NonTop4}
    (hB : rename (pairCollapse4 u₁ u₂) (topBSub P) ≠ 0) :
    rename (pairCollapse4 u₁ u₂) (topASub (invertPoly P)) ≠ 0 := by
  intro h0
  have hprod_ne : (∏ w : NonTop4, (X w : MvPolynomial NonTop4 K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w
  refine hB (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_)
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  have hfnz : ∀ w : NonTop4, f w ≠ 0 := fun w ↦ by simpa using hf w (Finset.mem_univ w)
  let g : NonTop4 → K := fun w ↦ (f w)⁻¹
  have hgnz : ∀ w : NonTop4, (g ∘ pairCollapse4 u₁ u₂) w ≠ 0 := fun w ↦ inv_ne_zero (hfnz _)
  have hev := congrArg (MvPolynomial.eval g) h0
  rw [map_zero, eval_rename, (eval_topABSub_invertPoly hMA (g ∘ pairCollapse4 u₁ u₂) hgnz).1] at hev
  have hpnz : (∏ w : NonTop4, (g ∘ pairCollapse4 u₁ u₂) w) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ hgnz w
  have hB0 := (mul_eq_zero.mp hev).resolve_left hpnz
  rw [eval_rename]
  have hfn : (f ∘ pairCollapse4 u₁ u₂) = fun w ↦ ((g ∘ pairCollapse4 u₁ u₂) w)⁻¹ := by
    funext w; simp [g]
  rwa [hfn]

/-- **Master 3-Variable Triangular Sweep Engine (Skipping One Weight-3 Coordinate):**
If `F : MvPolynomial NonTop4 K` is INDEPENDENT of `u_skip = ⟨lagW3 (dIdx r k_skip), _⟩`,
`φ` is injective on `upper_lt r`, and the 3 other lowers `k 0, k 1, k 2` (pairwise distinct and
distinct from `r` and `k_skip`) have a 3-variable lower-triangular sweep `v : Fin 3 → InitialVertex 4`
avoiding `φ '' (upper_lt r)` with `hnc` at `a₀`, then if `F` vanishes at `collapseUpperProf P φ a r`
on `{eval a Gopen ≠ 0 ∧ ∀ m, eval (a ∘ φ) (lowerA4 m) ≠ 0}`, then **`F = 0` IDENTICALLY**! -/
theorem eval_zero_of_triangular_sweep_skip1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k_skip : Fin 5) (hkr : k_skip ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne_skip : ∀ i : Fin 3, k i ≠ k_skip)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (hφ_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (Gopen : MvPolynomial (InitialVertex 4) K)
    (a₀ : InitialData 4 K) (ha₀_G : eval a₀ Gopen ≠ 0)
    (ha₀_low : ∀ m : Fin 5, m ≠ r → m ≠ k_skip → eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hnc : ∀ i : Fin 3, ∃ t₁ t₂ : K,
      eval (update a₀ (v i) t₁ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₂ ∘ φ) (lowerA4 (polyFn P) (k i)) ≠
      eval (update a₀ (v i) t₂ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₁ ∘ φ) (lowerA4 (polyFn P) (k i)))
    (F : MvPolynomial NonTop4 K)
    (hF_indep : ∀ (g : NonTop4 → K) (c : K),
      eval (update g ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩ c) F = eval g F)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, m ≠ r → m ≠ k_skip → eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    F = 0 := by
  classical
  set S_act : Finset (Fin 5) := (Finset.univ.erase r).erase k_skip
  -- Map `s : Fin 4` (weight-3 slots of `upper r`) to `Fin 3` for the 3 active slots:
  have hslot_bij (m : Fin 5) (hmr : m ≠ r) (hms : m ≠ k_skip) : ∃ i : Fin 3, k i = m := by
    have hcard : (Finset.image k Finset.univ).card = 3 := by
      rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
    have hsub : Finset.image k Finset.univ ⊆ S_act := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact Finset.mem_erase.mpr ⟨hk_ne_skip i, Finset.mem_erase.mpr ⟨hk_ne_r i, Finset.mem_univ _⟩⟩
    have hcard_tgt : S_act.card = 3 := by
      dsimp only [S_act]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : m ∈ Finset.image k Finset.univ := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hms, Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ _⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  let slotOf (i : Fin 3) : Fin 4 := dIdx r (k i)
  have hslot_succ (i : Fin 3) : r.succAbove (slotOf i) = k i := succAbove_dIdx_eq (hk_ne_r i).symm
  have hslot_inj : Function.Injective slotOf := fun i j h ↦ hk_inj (by rw [← hslot_succ i, ← hslot_succ j, h])
  have hslot_ne_skip (i : Fin 3) : slotOf i ≠ dIdx r k_skip := by
    intro heq; apply hk_ne_skip i
    rw [← hslot_succ i, heq, succAbove_dIdx_eq hkr.symm]
  choose t₁ t₂ ht_nc using hnc
  let subConst (w₀ : InitialVertex 4) (c : K) : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun w ↦ if w = w₀ then C c else X w
  let P_nc (i : Fin 3) : MvPolynomial (InitialVertex 4) K :=
    aeval (subConst (v i) (t₁ i)) (rename φ (lowerB4 (polyFn P) (k i))) *
      aeval (subConst (v i) (t₂ i)) (rename φ (lowerA4 (polyFn P) (k i))) -
    aeval (subConst (v i) (t₂ i)) (rename φ (lowerB4 (polyFn P) (k i))) *
      aeval (subConst (v i) (t₁ i)) (rename φ (lowerA4 (polyFn P) (k i)))
  have hev_subConst (w₀ : InitialVertex 4) (c : K) (a : InitialData 4 K) (R : MvPolynomial (InitialVertex 4) K) :
      eval a (aeval (subConst w₀ c) R) = eval (update a w₀ c) R := by
    rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [subConst]; by_cases hw : w = w₀
    · subst hw; simp
    · simp [hw, update_of_ne hw]
  have hPnc_a₀ (i : Fin 3) : eval a₀ (P_nc i) ≠ 0 := by
    dsimp only [P_nc]
    rw [map_sub, map_mul, map_mul, hev_subConst, hev_subConst, hev_subConst, hev_subConst,
      eval_rename, eval_rename, eval_rename, eval_rename]
    exact sub_ne_zero.mpr (ht_nc i)
  let ProdOpen : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m ∈ S_act, rename φ (lowerA4 (polyFn P) m)) * (∏ i : Fin 3, P_nc i)
  have hProdOpen_ne : ProdOpen ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval a₀) h0
    dsimp only [ProdOpen] at hev
    rw [map_zero, map_mul, map_mul, map_prod, map_prod] at hev
    have h1 : (∏ m ∈ S_act, eval a₀ (rename φ (lowerA4 (polyFn P) m))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
        rw [eval_rename]; exact ha₀_low m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
    have h2 : (∏ i : Fin 3, eval a₀ (P_nc i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hPnc_a₀ i
    exact mul_ne_zero (mul_ne_zero ha₀_G h1) h2 hev
  have hall_z (z : Fin 3 → K) :
      aeval (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          X (φ ⟨Fin.insertNth r true u.1, hw⟩)
        else if hex : ∃ i : Fin 3, slotOf i = lagW3Idx u.1 then
          C (z hex.choose)
        else C 0) F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProdOpen_ne fun a ha ↦ ?_
    dsimp only [ProdOpen] at ha
    rw [map_mul, map_mul, map_prod, map_prod] at ha
    have ha_G : eval a Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have ha_low (m : Fin 5) (hmr : m ≠ r) (hms : m ≠ k_skip) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2) m
        (Finset.mem_erase.mpr ⟨hms, Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ _⟩⟩)
      rwa [eval_rename] at hm
    have ha_nc (i : Fin 3) : eval a (P_nc i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) i (Finset.mem_univ i)
    let mkA (t : Fin 3 → K) : InitialData 4 K := fun w ↦
      if w = v 0 then t 0 else if w = v 1 then t 1 else if w = v 2 then t 2 else a w
    let subT : InitialVertex 4 → MvPolynomial (Fin 3) K := fun w ↦
      if w = v 0 then X 0 else if w = v 1 then X 1 else if w = v 2 then X 2 else C (a w)
    have hsubT_ev (t : Fin 3 → K) (R : MvPolynomial (InitialVertex 4) K) :
        eval t (aeval subT R) = eval (mkA t) R := by
      rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
      dsimp only [subT, mkA]; split_ifs <;> simp
    have hmkA_self : mkA (fun i ↦ a (v i)) = a := by
      funext w; dsimp only [mkA]; split_ifs with h0 h1 h2
      · rw [h0]
      · rw [h1]
      · rw [h2]
      · rfl
    let A_m (i : Fin 3) : MvPolynomial (Fin 3) K := aeval subT (rename φ (lowerA4 (polyFn P) (k i)))
    let B_m (i : Fin 3) : MvPolynomial (Fin 3) K := aeval subT (rename φ (lowerB4 (polyFn P) (k i)))
    let M : MvPolynomial (Fin 3) K :=
      aeval subT Gopen * (∏ m ∈ S_act, aeval subT (rename φ (lowerA4 (polyFn P) m))) *
      (∏ i : Fin 3, aeval subT (P_nc i))
    have hM_ne : M ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun i ↦ a (v i))) h0
      dsimp only [M] at hev
      rw [map_zero, map_mul, map_mul, map_prod, map_prod] at hev
      simp_rw [hsubT_ev, hmkA_self, eval_rename] at hev
      have h1 : (∏ m ∈ S_act, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦
          ha_low m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
      have h2 : (∏ i : Fin 3, eval a (P_nc i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_nc i
      exact mul_ne_zero (mul_ne_zero ha_G h1) h2 hev
    have hAB_tri (i : Fin 3) (t t' : Fin 3 → K) (heq : ∀ j : Fin 3, j ≤ i → t j = t' j) :
        eval t (A_m i) = eval t' (A_m i) ∧ eval t (B_m i) = eval t' (B_m i) := by
      have hcomp : (mkA t ∘ φ ∘ lowerInitSub (k i)) = (mkA t' ∘ φ ∘ lowerInitSub (k i)) := by
        funext u; dsimp only [Function.comp_apply, mkA]
        set w := φ (lowerInitSub (k i) u)
        have hlt_ne (j : Fin 3) (hij : i < j) : w ≠ v j := hv_tri i j hij u
        by_cases h0 : w = v 0
        · rw [ite_eq_left h0, ite_eq_left h0]; exact heq 0 (Fin.zero_le i)
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases h1 : w = v 1
          · rw [ite_eq_left h1, ite_eq_left h1]
            exact heq 1 (not_lt.mp fun hlt ↦ hlt_ne 1 hlt h1)
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : w = v 2
            · rw [ite_eq_left h2, ite_eq_left h2]
              exact heq 2 (not_lt.mp fun hlt ↦ hlt_ne 2 hlt h2)
            · rw [ite_eq_right h2, ite_eq_right h2]
      constructor
      · dsimp only [A_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename,
          lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
        exact congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) hcomp
      · dsimp only [B_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename,
          lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
        exact congrArg (fun g ↦ MvPolynomial.eval g (topBSub P)) hcomp
    let Fz : MvPolynomial (Fin 3) K :=
      aeval (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          C (a (φ ⟨Fin.insertNth r true u.1, hw⟩))
        else if hex : ∃ i : Fin 3, slotOf i = lagW3Idx u.1 then
          X hex.choose
        else C 0) F
    have hFz_ev (w : Fin 3 → K) :
        eval w Fz = eval (fun u : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
            a (φ ⟨Fin.insertNth r true u.1, hw⟩)
          else if hex : ∃ i : Fin 3, slotOf i = lagW3Idx u.1 then
            w hex.choose
          else 0) F := by
      dsimp only [Fz]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
      split_ifs <;> simp
    have hFz_van_t (t : Fin 3 → K) (htM : eval t M ≠ 0) :
        eval (fun i : Fin 3 ↦ -eval t (B_m i) / eval t (A_m i)) Fz = 0 := by
      dsimp only [M] at htM
      rw [map_mul, map_mul, map_prod, map_prod] at htM
      have hG_mk : eval (mkA t) Gopen ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).1
        rwa [hsubT_ev] at h1
      have hlow_mk (m : Fin 5) (hmr : m ≠ r) (hms : m ≠ k_skip) : eval (mkA t ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
        have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).2) m
          (Finset.mem_erase.mpr ⟨hms, Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ _⟩⟩)
        rwa [hsubT_ev, eval_rename] at h1
      have hvan_mk := hvan (mkA t) hG_mk hlow_mk
      rw [hFz_ev, ← hF_indep _ (collapseUpperProf P φ (mkA t) r ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩)]
      refine (congrArg (fun g ↦ MvPolynomial.eval g F) ?_).trans hvan_mk
      funext u
      by_cases hu : u = ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩
      · subst hu; rw [update_self]
      · rw [update_of_ne hu]; dsimp only [collapseUpperProf]
        split_ifs with hw hex
        · dsimp only [mkA]
          rw [ite_eq_right (hv_not_up 0 u hw), ite_eq_right (hv_not_up 1 u hw), ite_eq_right (hv_not_up 2 u hw)]
        · have hw3 : Cube.weight u.1 = 3 := by
            have h1 := weight_insertNth_true' r u.1
            have hle := Cube.CountingCompletion.weight_le u.1
            have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
            omega
          have hmiss := missCoord_insertNth_true_wt3' r u.1 hw3
          have hkm : missCoord (Fin.insertNth r true u.1) = k hex.choose :=
            hmiss.trans ((congrArg r.succAbove hex.choose_spec.symm).trans (hslot_succ hex.choose))
          dsimp only [A_m, B_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename, hkm]
        · exfalso
          have hw3 : Cube.weight u.1 = 3 := by
            have h1 := weight_insertNth_true' r u.1
            have hle := Cube.CountingCompletion.weight_le u.1
            have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
            omega
          have hmiss := missCoord_insertNth_true_wt3' r u.1 hw3
          have hmr : r.succAbove (lagW3Idx u.1) ≠ r := Fin.succAbove_ne r _
          have hms : r.succAbove (lagW3Idx u.1) ≠ k_skip := by
            intro heq
            have hsr : r.succAbove (dIdx r k_skip) = k_skip := succAbove_dIdx_eq hkr.symm
            have hidx := Fin.succAbove_right_injective (heq.trans hsr.symm)
            exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
          obtain ⟨i, hi⟩ := hslot_bij _ hmr hms
          exact hex ⟨i, Fin.succAbove_right_injective ((hslot_succ i).trans hi)⟩
    let mkPoly (i : Fin 3) (t : Fin 3 → K) (R : MvPolynomial (Fin 3) K) : Polynomial K :=
      aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) R
    have hmkPoly_ev (i : Fin 3) (t : Fin 3 → K) (R : MvPolynomial (Fin 3) K) (x : K) :
        (mkPoly i t R).eval x = eval (update t i x) R := by
      dsimp only [mkPoly]
      have h1 : (aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) R).eval x =
          eval (fun j ↦ (if j = i then Polynomial.X else Polynomial.C (t j)).eval x) R := by
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, update_of_ne hj]
    have hnc_at (i : Fin 3) (t : Fin 3 → K) (hP : eval t (aeval subT (P_nc i)) ≠ 0) :
        ∃ x₁ x₂ : K, (mkPoly i t (B_m i)).eval x₁ * (mkPoly i t (A_m i)).eval x₂ ≠
          (mkPoly i t (B_m i)).eval x₂ * (mkPoly i t (A_m i)).eval x₁ := by
      refine ⟨t₁ i, t₂ i, ?_⟩
      rw [hmkPoly_ev, hmkPoly_ev, hmkPoly_ev, hmkPoly_ev]
      rw [hsubT_ev] at hP
      dsimp only [P_nc] at hP
      rw [map_sub, map_mul, map_mul, hev_subConst, hev_subConst, hev_subConst, hev_subConst,
        eval_rename, eval_rename, eval_rename, eval_rename] at hP
      have hupd (x : K) : mkA (update t i x) = update (mkA t) (v i) x := by
        funext w; dsimp only [mkA]
        by_cases hw : w = v i
        · subst hw; rw [update_self]
          match i with
          | 0 => simp
          | 1 => simp [show v 1 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide)]
          | 2 => simp [show v 2 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide),
                       show v 2 ≠ v 1 from fun h ↦ absurd (hv_inj h) (by decide)]
        · rw [update_of_ne hw]; split_ifs with h0 h1 h2
          · rw [update_of_ne (fun heq ↦ hw (h0.trans (congrArg v heq)))]
          · rw [update_of_ne (fun heq ↦ hw (h1.trans (congrArg v heq)))]
          · rw [update_of_ne (fun heq ↦ hw (h2.trans (congrArg v heq)))]
          · rfl
      dsimp only [A_m, B_m]; simp_rw [hsubT_ev, eval_rename, hupd]; exact sub_ne_zero.mp hP
    have hstep_inf (i : Fin 3) (t : Fin 3 → K) (htM : eval t M ≠ 0) :
        ({z : K | ∃ x : K, eval (update t i x) M ≠ 0 ∧
          -eval (update t i x) (B_m i) / eval (update t i x) (A_m i) = z}).Infinite := by
      have hMt : mkPoly i t M ≠ 0 := fun h0 ↦ htM (by
        have := congrArg (Polynomial.eval (t i)) h0
        rwa [Polynomial.eval_zero, hmkPoly_ev, update_eq_self] at this)
      have hAi_ne : eval t (A_m i) ≠ 0 := by
        dsimp only [M] at htM; rw [map_mul, map_mul, map_prod, map_prod] at htM
        exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).2) (k i)
          (Finset.mem_erase.mpr ⟨hk_ne_skip i, Finset.mem_erase.mpr ⟨hk_ne_r i, Finset.mem_univ _⟩⟩)
      have hAit : mkPoly i t (A_m i) ≠ 0 := fun h0 ↦ hAi_ne (by
        have := congrArg (Polynomial.eval (t i)) h0
        rwa [Polynomial.eval_zero, hmkPoly_ev, update_eq_self] at this)
      have hPnc_t : eval t (aeval subT (P_nc i)) ≠ 0 := by
        dsimp only [M] at htM; rw [map_mul, map_mul, map_prod, map_prod] at htM
        exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).2) i (Finset.mem_univ i)
      refine (rat_image_infinite hAit hMt (hnc_at i t hPnc_t)).mono fun z hz ↦ ?_
      rcases hz with ⟨x, _, hMx, hzx⟩
      rw [hmkPoly_ev] at hMx; rw [hmkPoly_ev, hmkPoly_ev] at hzx
      exact ⟨x, hMx, hzx⟩
    have hFz0 : Fz = 0 := by
      have h2 (t : Fin 3 → K) (htM : eval t M ≠ 0) (y2 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0), -eval t (B_m 1) / eval t (A_m 1), y2 ] Fz = 0 := by
        let w : Fin 3 → K := ![ -eval t (B_m 0) / eval t (A_m 0), -eval t (B_m 1) / eval t (A_m 1), 0 ]
        have hp0 : mkPoly 2 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 2 t htM) fun z2 hz2 ↦ ?_
          rcases hz2 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hv := hFz_van_t (update t 2 x) hMx
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 => have ht := hAB_tri 0 (update t 2 x) t (fun m hm ↦ update_of_ne (by omega) _ _); simp [w, ht.1, ht.2]
          | 1 => have ht := hAB_tri 1 (update t 2 x) t (fun m hm ↦ update_of_ne (by omega) _ _); simp [w, ht.1, ht.2]
          | 2 => simp [w]
        have hev := congrArg (Polynomial.eval y2) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
      have h1 (t : Fin 3 → K) (htM : eval t M ≠ 0) (y1 y2 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0), y1, y2 ] Fz = 0 := by
        let w : Fin 3 → K := ![ -eval t (B_m 0) / eval t (A_m 0), 0, y2 ]
        have hp0 : mkPoly 1 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 1 t htM) fun z1 hz1 ↦ ?_
          rcases hz1 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hv := h2 (update t 1 x) hMx y2
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 => have ht := hAB_tri 0 (update t 1 x) t (fun m hm ↦ update_of_ne (by omega) _ _); simp [w, ht.1, ht.2]
          | 1 => simp [w]
          | 2 => simp [w]
        have hev := congrArg (Polynomial.eval y1) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
      obtain ⟨t₀, ht₀M⟩ := CubeType.exists_eval_ne_zero_iff.mpr hM_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 3) K) ≠ 0) fun y _ ↦ ?_
      let w : Fin 3 → K := ![ 0, y 1, y 2 ]
      have hp0 : mkPoly 0 w Fz = 0 := by
        refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 0 t₀ ht₀M) fun z0 hz0 ↦ ?_
        rcases hz0 with ⟨x, hMx, rfl⟩
        rw [hmkPoly_ev]
        have hv := h1 (update t₀ 0 x) hMx (y 1) (y 2)
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
      have hev := congrArg (Polynomial.eval (y 0)) hp0
      rw [Polynomial.eval_zero, hmkPoly_ev] at hev
      refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
      funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
    have hev := congrArg (MvPolynomial.eval z) hFz0
    rw [map_zero, hFz_ev] at hev
    rw [eval_aeval_eq]
    refine (congrArg (fun g ↦ MvPolynomial.eval g F) ?_).trans hev
    funext u; split_ifs with hw hex <;> simp
  -- Step 3: Lift any `g : NonTop4 → K`!
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  let S := {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4}
  let emb : S → InitialVertex 4 := fun u ↦ φ ⟨Fin.insertNth r true u.1.1, u.2⟩
  let a : InitialData 4 K := fun w ↦ if hex : ∃ u : S, emb u = w then g hex.choose.1 else 0
  let z : Fin 3 → K := fun i ↦ g ⟨lagW3 (slotOf i), lagW3_ne_top4V _⟩
  have hev := congrArg (MvPolynomial.eval a) (hall_z z)
  rw [map_zero, eval_aeval_eq] at hev
  rw [← hF_indep g 0]
  refine (congrArg (fun f' ↦ MvPolynomial.eval f' F) ?_).trans hev
  funext u
  by_cases hu : u = ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩
  · subst hu; rw [update_self]
    have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 (dIdx r k_skip))) < 4 := by
      have := weight_insertNth_true' r (lagW3 (dIdx r k_skip)); have := weight_lagW3 (dIdx r k_skip); omega
    have hno : ¬ ∃ i : Fin 3, slotOf i = lagW3Idx (lagW3 (dIdx r k_skip)) := by
      rintro ⟨i, hi⟩
      rw [lagW3Idx_lagW3_eq] at hi
      exact hslot_ne_skip i hi
    simp [hnotlt, hno]
  · rw [update_of_ne hu]; split_ifs with hw hex
    · rw [eval_X]
      have hex' : ∃ u' : S, emb u' = emb ⟨u, hw⟩ := ⟨⟨u, hw⟩, rfl⟩
      change g u = a (emb ⟨u, hw⟩)
      simp only [a, hex', ↓reduceDIte]
      exact congrArg (fun u' : S ↦ g u'.1) (hφ_inj hex'.choose_spec).symm
    · rw [eval_C]; dsimp only [z]
      have hw3 : Cube.weight u.1 = 3 := by
        have h1 := weight_insertNth_true' r u.1
        have hle := Cube.CountingCompletion.weight_le u.1
        have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
        omega
      have hu_eq : u = ⟨lagW3 (slotOf hex.choose), lagW3_ne_top4V _⟩ :=
        Subtype.ext (by dsimp only; rw [hex.choose_spec, lagW3_lagW3Idx' u.1 hw3])
      exact congrArg g hu_eq
    · exfalso
      have hw3 : Cube.weight u.1 = 3 := by
        have h1 := weight_insertNth_true' r u.1
        have hle := Cube.CountingCompletion.weight_le u.1
        have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
        omega
      have hmr : r.succAbove (lagW3Idx u.1) ≠ r := Fin.succAbove_ne r _
      have hms : r.succAbove (lagW3Idx u.1) ≠ k_skip := by
        intro heq
        have hsr : r.succAbove (dIdx r k_skip) = k_skip := succAbove_dIdx_eq hkr.symm
        have hidx := Fin.succAbove_right_injective (heq.trans hsr.symm)
        exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
      obtain ⟨i, hi⟩ := hslot_bij _ hmr hms
      exact hex ⟨i, Fin.succAbove_right_injective ((hslot_succ i).trans hi)⟩

/-- **Nonvanishing of `(A(upper r), B(upper r))` from ANY 3-Variable Triangular Sweep:**
If `φ` is injective on `upper_lt r` and 3 of the 4 lowers feeding into `upper r` have a 3-variable
lower-triangular sweep with `ha₀_low`, then `clearedCollapseUpper P φ r (topASub P) ≠ 0 ∨
clearedCollapseUpper P φ r (topBSub P) ≠ 0`! -/
theorem exists_upper_AB_ne_zero_of_sweep3_erase [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k_skip : Fin 5) (hkr : k_skip ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne_skip : ∀ i : Fin 3, k i ≠ k_skip)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (hφ_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (a₀ : InitialData 4 K) (ha₀_low : ∀ m : Fin 5, m ≠ r → eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hnc : ∀ i : Fin 3, ∃ t₁ t₂ : K,
      eval (update a₀ (v i) t₁ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₂ ∘ φ) (lowerA4 (polyFn P) (k i)) ≠
      eval (update a₀ (v i) t₂ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₁ ∘ φ) (lowerA4 (polyFn P) (k i))) :
    clearedCollapseUpper P φ r (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ r (topBSub P) ≠ 0 := by
  by_contra hboth; push_neg at hboth
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  have hW0 : wronskianSub P ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep_skip1 h.multiAffine φ r k_skip hkr k hk_inj hk_ne_r hk_ne_skip
      v hv_inj hφ_inj hv_not_up hv_tri (rename φ (lowerA4 (polyFn P) k_skip)) a₀
      (by rw [eval_rename]; exact ha₀_low k_skip hkr) (fun m hmr _ ↦ ha₀_low m hmr) hnc
      (wronskianSub P ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩)
      (eval_update_wronskianSub_self h.multiAffine _) fun a ha_skip hlow_a ↦ ?_
    have hlow_all (m : Fin 5) (hmr : m ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      by_cases hms : m = k_skip
      · subst hms; rwa [eval_rename] at ha_skip
      · exact hlow_a m hmr hms
    have hprod_ne : (∏ m ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow_all m (Finset.mem_erase.mp hm).1
    have hA0 : eval (collapseUpperProf P φ a r) (topASub P) = 0 := by
      have h1 := congrArg (MvPolynomial.eval a) hboth.1
      rw [map_zero, eval_clearedCollapseUpper_erase φ r _ hAdeg a hlow_all] at h1
      exact (mul_eq_zero.mp h1).resolve_left hprod_ne
    have hB0 : eval (collapseUpperProf P φ a r) (topBSub P) = 0 := by
      have h1 := congrArg (MvPolynomial.eval a) hboth.2
      rw [map_zero, eval_clearedCollapseUpper_erase φ r _ hBdeg a hlow_all] at h1
      exact (mul_eq_zero.mp h1).resolve_left hprod_ne
    exact eval_wronskianSub_eq_zero_of_common_root h.multiAffine
      ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩ (collapseUpperProf P φ a r)
      (collapseUpperProf P φ a r ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩)
      (by rwa [update_eq_self]) (by rwa [update_eq_self])
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW0

theorem exists_upper_AB_ne_zero_of_sweep3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k_skip : Fin 5) (hkr : k_skip ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne_skip : ∀ i : Fin 3, k i ≠ k_skip)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (hφ_inj : Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (a₀ : InitialData 4 K) (ha₀_low : ∀ m : Fin 5, eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hnc : ∀ i : Fin 3, ∃ t₁ t₂ : K,
      eval (update a₀ (v i) t₁ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₂ ∘ φ) (lowerA4 (polyFn P) (k i)) ≠
      eval (update a₀ (v i) t₂ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₁ ∘ φ) (lowerA4 (polyFn P) (k i))) :
    clearedCollapseUpper P φ r (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ r (topBSub P) ≠ 0 :=
  exists_upper_AB_ne_zero_of_sweep3_erase h φ r k_skip hkr k hk_inj hk_ne_r hk_ne_skip v hv_inj
    hφ_inj hv_not_up hv_tri a₀ (fun m _ ↦ ha₀_low m) hnc

/-- Helper: nonconstancy of `Z_m` in `e₀` from a nonvanishing `wronskianSub` at `a₀`, when
`φ (lowerInitSub m u) = e₀ ↔ u = v₀`! -/
theorem exists_nc_of_wronskian_at_slot [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4)
    (m : Fin 5) (e₀ : InitialVertex 4) (v₀ : NonTop4)
    (hiff : ∀ u : NonTop4, φ (lowerInitSub m u) = e₀ ↔ u = v₀)
    (a₀ : InitialData 4 K)
    (hW : eval (a₀ ∘ φ ∘ lowerInitSub m) (wronskianSub P v₀) ≠ 0) :
    ∃ t₁ t₂ : K,
      eval (update a₀ e₀ t₁ ∘ φ) (lowerB4 (polyFn P) m) *
        eval (update a₀ e₀ t₂ ∘ φ) (lowerA4 (polyFn P) m) ≠
      eval (update a₀ e₀ t₂ ∘ φ) (lowerB4 (polyFn P) m) *
        eval (update a₀ e₀ t₁ ∘ φ) (lowerA4 (polyFn P) m) := by
  obtain ⟨t₁, -, ht₁⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
    ({a₀ e₀} : Set K).toFinite).nonempty
  have hne : t₁ ≠ a₀ e₀ := fun heq ↦ ht₁ heq
  refine ⟨t₁, a₀ e₀, ?_⟩
  rw [update_eq_self]
  have hcomp : ((update a₀ e₀ t₁ ∘ φ) ∘ lowerInitSub m) = update (a₀ ∘ φ ∘ lowerInitSub m) v₀ t₁ := by
    funext u; dsimp only [Function.comp_apply]
    by_cases hu : u = v₀
    · rw [hu, update_self, (hiff v₀).mpr rfl, update_self]
    · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu ((hiff u).mp heq))]; rfl
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
    eval_rename, eval_rename, eval_rename, eval_rename, hcomp]
  have hAdeg : (topASub P).degreeOf v₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v₀
  have hBdeg : (topBSub P).degreeOf v₀ ≤ 1 := degreeOf_restrictNonTop_le hMA v₀
  have hA1 := eval_update_of_degreeOf_le_one hAdeg (a₀ ∘ φ ∘ lowerInitSub m) t₁
  have hA0 := eval_update_of_degreeOf_le_one hAdeg (a₀ ∘ φ ∘ lowerInitSub m) ((a₀ ∘ φ ∘ lowerInitSub m) v₀)
  rw [update_eq_self] at hA0
  have hB1 := eval_update_of_degreeOf_le_one hBdeg (a₀ ∘ φ ∘ lowerInitSub m) t₁
  have hB0 := eval_update_of_degreeOf_le_one hBdeg (a₀ ∘ φ ∘ lowerInitSub m) ((a₀ ∘ φ ∘ lowerInitSub m) v₀)
  rw [update_eq_self] at hB0
  have hcur : (a₀ ∘ φ ∘ lowerInitSub m) v₀ = a₀ e₀ := by
    dsimp only [Function.comp_apply]; rw [(hiff v₀).mpr rfl]
  intro heq
  change eval (update (a₀ ∘ φ ∘ lowerInitSub m) v₀ t₁) (topBSub P) *
      eval (a₀ ∘ φ ∘ lowerInitSub m) (topASub P) =
    eval (a₀ ∘ φ ∘ lowerInitSub m) (topBSub P) *
      eval (update (a₀ ∘ φ ∘ lowerInitSub m) v₀ t₁) (topASub P) at heq
  have hmul : (t₁ - a₀ e₀) * eval (a₀ ∘ φ ∘ lowerInitSub m) (wronskianSub P v₀) = 0 := by
    rw [wronskianSub, map_sub, map_mul, map_mul]
    rw [hcur] at hA0 hB0
    linear_combination -heq +
      eval (a₀ ∘ φ ∘ lowerInitSub m) (topASub P) * (hB1 - hB0) -
      eval (a₀ ∘ φ ∘ lowerInitSub m) (topBSub P) * (hA1 - hA0)
  exact hW ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))

/-! ## 5. Claim I (Self-Pair 3-Variable Collapse), Component-1 Propagation & 4-Hyperplane Pigeonhole -/

/-- Helper: given a `W₂`-pair `(e₁, e₂) = (w2Init p q₁, w2Init p q₂)` (`p, q₁, q₂, r₁, r₂` all 5
distinct in `Fin 5`), `φ = pairCollapse5 e₁ e₂` is injective on `lower k` for `k ∈ {p, q₁, q₂}`
and on `upper_lt k` for `k ∈ {q₁, q₂, r₁, r₂}`! -/
theorem pairCollapse5_w2_lower_inj {p q₁ q₂ r₁ r₂ : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (_hq : q₁ ≠ q₂)
    (_hdisj : ({p, q₁, q₂, r₁, r₂} : Finset (Fin 5)).card = 5)
    {k : Fin 5} (hk : k = p ∨ k = q₁ ∨ k = q₂) :
    Function.Injective (pairCollapse5 (w2Init p q₁ hpq1) (w2Init p q₂ hpq2) ∘ lowerInitSub k) := by
  intro u v heq
  have hbit_low (x : NonTop4) : (lowerInitSub k x).1 k = false := by
    simp [lowerInitSub, lowerInit]
  have hbit_w2 (a b : Fin 5) (hab : a ≠ b) (m : Fin 5) :
      (w2Init a b hab).1 m = decide (m = a ∨ m = b) := rfl
  have hne_either : (∀ x : NonTop4, lowerInitSub k x ≠ w2Init p q₁ hpq1) ∨
      (∀ x : NonTop4, lowerInitSub k x ≠ w2Init p q₂ hpq2) := by
    rcases hk with rfl | rfl | rfl
    · left; intro x hx; have := congrArg (fun w : InitialVertex 4 ↦ w.1 k) hx
      rw [hbit_low, hbit_w2] at this; simp at this
    · left; intro x hx; have := congrArg (fun w : InitialVertex 4 ↦ w.1 k) hx
      rw [hbit_low, hbit_w2] at this; simp at this
    · right; intro x hx; have := congrArg (fun w : InitialVertex 4 ↦ w.1 k) hx
      rw [hbit_low, hbit_w2] at this; simp at this
  dsimp only [Function.comp_apply, pairCollapse5] at heq
  split_ifs at heq with hu hv hv
  · exact lowerInitSub_injective k (hu.trans hv.symm)
  · rcases hne_either with h1 | h2
    · exact absurd heq.symm (h1 v)
    · exact absurd hu (h2 u)
  · rcases hne_either with h1 | h2
    · exact absurd heq (h1 u)
    · exact absurd hv (h2 v)
  · exact lowerInitSub_injective k heq

theorem pairCollapse5_w2_upper_inj {p q₁ q₂ r₁ r₂ : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hq : q₁ ≠ q₂)
    (_hdisj : ({p, q₁, q₂, r₁, r₂} : Finset (Fin 5)).card = 5)
    {k : Fin 5} (hk : k ≠ p) :
    Function.Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth k true u.1) < 4} ↦
      pairCollapse5 (w2Init p q₁ hpq1) (w2Init p q₂ hpq2) ⟨Fin.insertNth k true u.1.1, u.2⟩) := by
  intro u v heq
  have hbit_up (x : {u : NonTop4 // Cube.weight (Fin.insertNth k true u.1) < 4}) :
      (⟨Fin.insertNth k true x.1.1, x.2⟩ : InitialVertex 4).1 k = true := by simp
  have hbit_w2 (a b : Fin 5) (hab : a ≠ b) (m : Fin 5) :
      (w2Init a b hab).1 m = decide (m = a ∨ m = b) := rfl
  have hne_either : (∀ x : {u : NonTop4 // Cube.weight (Fin.insertNth k true u.1) < 4},
        (⟨Fin.insertNth k true x.1.1, x.2⟩ : InitialVertex 4) ≠ w2Init p q₁ hpq1) ∨
      (∀ x : {u : NonTop4 // Cube.weight (Fin.insertNth k true u.1) < 4},
        (⟨Fin.insertNth k true x.1.1, x.2⟩ : InitialVertex 4) ≠ w2Init p q₂ hpq2) := by
    by_cases hkq1 : k = q₁
    · subst hkq1; right; intro x hx; have := congrArg (fun w : InitialVertex 4 ↦ w.1 k) hx
      rw [hbit_up, hbit_w2] at this; simp [hk, hq] at this
    · left; intro x hx; have := congrArg (fun w : InitialVertex 4 ↦ w.1 k) hx
      rw [hbit_up, hbit_w2] at this; simp [hk, hkq1] at this
  have hmk_inj (x y : {u : NonTop4 // Cube.weight (Fin.insertNth k true u.1) < 4})
      (h : (⟨Fin.insertNth k true x.1.1, x.2⟩ : InitialVertex 4) = ⟨Fin.insertNth k true y.1.1, y.2⟩) : x = y := by
    apply Subtype.ext; apply Subtype.ext
    have h1 : Fin.insertNth (α := fun _ ↦ Bool) k true x.1.1 =
        Fin.insertNth (α := fun _ ↦ Bool) k true y.1.1 := congrArg Subtype.val h
    exact (Fin.removeNth_insertNth (α := fun _ ↦ Bool) k true x.1.1).symm.trans
      ((congrArg (Fin.removeNth k) h1).trans (Fin.removeNth_insertNth (α := fun _ ↦ Bool) k true y.1.1))
  dsimp only [pairCollapse5] at heq
  split_ifs at heq with hu hv hv
  · exact hmk_inj u v (hu.trans hv.symm)
  · rcases hne_either with h1 | h2
    · exact absurd heq.symm (h1 v)
    · exact absurd hu (h2 u)
  · rcases hne_either with h1 | h2
    · exact absurd heq (h1 u)
    · exact absurd hv (h2 v)
  · exact hmk_inj u v heq

theorem w2Init_weight_eq (p q : Fin 5) (hpq : p ≠ q) :
    Cube.weight (w2Init p q hpq).1 = 2 := by
  revert p q hpq; decide

theorem edgeY5_weight_eq (a b : Fin 5) (hab : a ≠ b) :
    Cube.weight (edgeY5 a b hab).1 = 3 := by
  revert a b hab; decide

theorem pairCollapse5_w2_eq_edgeY5_iff {p q₁ q₂ a b : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hab : a ≠ b) (w : InitialVertex 4) :
    pairCollapse5 (w2Init p q₁ hpq1) (w2Init p q₂ hpq2) w = edgeY5 a b hab ↔ w = edgeY5 a b hab := by
  have hw_e1 := w2Init_weight_eq p q₁ hpq1
  have hw_e2 := w2Init_weight_eq p q₂ hpq2
  have hw_y := edgeY5_weight_eq a b hab
  have h1 : w2Init p q₁ hpq1 ≠ edgeY5 a b hab := fun h ↦ by rw [h, hw_y] at hw_e1; omega
  have h2 : w2Init p q₂ hpq2 ≠ edgeY5 a b hab := fun h ↦ by rw [h, hw_y] at hw_e2; omega
  dsimp only [pairCollapse5]
  split_ifs with hw
  · subst hw; exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
  · rfl

theorem lowerInitSub_eq_edgeY5_iff {r k : Fin 5} (hrk : r ≠ k) (u : NonTop4) :
    lowerInitSub k u = edgeY5 r k hrk ↔ u = ⟨lagW3 (dIdx k r), lagW3_ne_top4V _⟩ := by
  revert r k hrk u; decide

theorem pairCollapse5_w2_upper_ne_edgeY5 {p q₁ q₂ r k : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hrk : r ≠ k)
    (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4) :
    pairCollapse5 (w2Init p q₁ hpq1) (w2Init p q₂ hpq2) ⟨Fin.insertNth r true u.1, hw⟩ ≠ edgeY5 r k hrk := by
  rw [ne_eq, pairCollapse5_w2_eq_edgeY5_iff]
  intro heq
  have h1 : (⟨Fin.insertNth r true u.1, hw⟩ : InitialVertex 4).1 r = true := by simp
  have h2 : (edgeY5 r k hrk).1 r = false := by simp [edgeY5_val]
  exact (by decide : true ≠ false) (h1.symm.trans ((congrArg (fun w : InitialVertex 4 ↦ w.1 r) heq).trans h2))

theorem pairCollapse5_w2_lower_ne_edgeY5 {p q₁ q₂ r k m : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) {hrk : r ≠ k} (hmr : m ≠ r) (hmk : m ≠ k) (u : NonTop4) :
    pairCollapse5 (w2Init p q₁ hpq1) (w2Init p q₂ hpq2) (lowerInitSub m u) ≠ edgeY5 r k hrk := by
  rw [ne_eq, pairCollapse5_w2_eq_edgeY5_iff]
  exact edgeY5_not_in_lower hrk hmr hmk u

theorem lowerInitSub_weight (k : Fin 5) (u : NonTop4) :
    Cube.weight (lowerInitSub k u).1 = Cube.weight u.1 := by
  simp [lowerInitSub, lowerInit, Cube.CountingCompletion.weight_insertNth]

theorem dIdx_injective_on_ne {q a b : Fin 5} (ha : a ≠ q) (hb : b ≠ q)
    (h : dIdx q a = dIdx q b) : a = b := by
  revert q a b ha hb h; decide

theorem succAbove_dIdx_b3 (a b : Fin 5) (h : b ≠ a) : a.succAbove (dIdx a b) = b := by
  revert a b h; decide

theorem lowerInitSub_lagW3_dIdx (r₁ r₂ : Fin 5) (h : r₁ ≠ r₂) :
    lowerInitSub r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ = edgeY5 r₁ r₂ h := by
  revert r₁ r₂ h; decide

theorem fin5_mem_of_card5_ne2 {a b c d e m : Fin 5}
    (h : ({a, b, c, d, e} : Finset (Fin 5)).card = 5) (h1 : m ≠ d) (h2 : m ≠ e) :
    m = a ∨ m = b ∨ m = c := by
  have huniv : ({a, b, c, d, e} : Finset (Fin 5)) = Finset.univ := Finset.eq_univ_of_card _ h
  have hm : m ∈ ({a, b, c, d, e} : Finset (Fin 5)) := huniv.symm ▸ Finset.mem_univ m
  simp only [Finset.mem_insert, Finset.mem_singleton, h1, h2, or_false] at hm
  exact hm

theorem fin5_card5_pairs {a b c d e : Fin 5}
    (h : ({a, b, c, d, e} : Finset (Fin 5)).card = 5) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have hle4 (w x y z : Fin 5) : ({w, x, y, z} : Finset (Fin 5)).card ≤ 4 := by
    have h1 := Finset.card_insert_le w ({x, y, z} : Finset (Fin 5))
    have h2 := Finset.card_insert_le x ({y, z} : Finset (Fin 5))
    have h3 := Finset.card_insert_le y ({z} : Finset (Fin 5))
    simp only [Finset.card_singleton] at h3; omega
  have hkill (w x y z : Fin 5) (hsub : ({a, b, c, d, e} : Finset (Fin 5)) ⊆ {w, x, y, z}) : False := by
    have := (Finset.card_le_card hsub).trans (hle4 w x y z); omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro heq; exact hkill b c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill b c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill b c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill b c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill a c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill a c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill a c d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill a b d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill a b d e (fun x hx ↦ by simp_all)
  · intro heq; exact hkill a b c e (fun x hx ↦ by simp_all)

theorem pairCollapse5_w2_lower_eq_edgeY5_iff {p q₁ q₂ r k : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hrk : r ≠ k) (u : NonTop4) :
    pairCollapse5 (w2Init p q₁ hpq1) (w2Init p q₂ hpq2) (lowerInitSub k u) = edgeY5 r k hrk ↔
      u = ⟨lagW3 (dIdx k r), lagW3_ne_top4V _⟩ := by
  rw [pairCollapse5_w2_eq_edgeY5_iff]
  exact lowerInitSub_eq_edgeY5_iff hrk u

theorem fin3_lt_cases {P : Fin 3 → Fin 3 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2)
    (i j : Fin 3) (hij : i < j) : P i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

theorem fin4_lt_cases {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3)
    (i j : Fin 4) (hij : i < j) : P i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption

set_option maxHeartbeats 1600000 in
/-- **Claim I (`selfPair_ratio_only_dep_3vars`):**
For any pairwise-distinct `a, b, c, d : Fin 4`, if `WronskianZeroOnPair P (w2Sub a b _) (w2Sub a c _) ⟨lagW3 d, _⟩`,
then `B/A` on `{w_{ab} = w_{ac}}` depends ONLY on the 3 variables `{w_{ab}, w_{bc}, lagW3 a}`! -/
theorem selfPair_ratio_only_dep_3vars [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hW0 : WronskianZeroOnPair P (w2Sub a b hab) (w2Sub a c hac) ⟨lagW3 d, lagW3_ne_top4V d⟩) :
    ∃ R_A R_B : MvPolynomial NonTop4 K, (R_A ≠ 0 ∨ R_B ≠ 0) ∧
      (∀ v : NonTop4, v ∉ ({w2Sub a b hab, w2Sub b c hbc, ⟨lagW3 a, lagW3_ne_top4V a⟩} : Finset NonTop4) →
        R_A.degreeOf v = 0 ∧ R_B.degreeOf v = 0) ∧
      ∀ f : NonTop4 → K, f (w2Sub a b hab) = f (w2Sub a c hac) →
        eval f (topBSub P) * eval f R_A = eval f (topASub P) * eval f R_B := by
  letI := Classical.decEq (MvPolynomial (InitialVertex 4) K)
  set u₁ : NonTop4 := w2Sub a b hab
  set u₂ : NonTop4 := w2Sub a c hac
  -- Case 0: if `topASub P` vanishes identically on `H = {u₁ = u₂}`, take `R_A = 0, R_B = 1`!
  by_cases hA_zero : rename (pairCollapse4 u₁ u₂) (topASub P) = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, fun v _ ↦ ⟨by simp, by simp⟩, fun f hf ↦ ?_⟩
    have hcomp : f = f ∘ pairCollapse4 u₁ u₂ := by
      funext w; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hw
      · subst hw; exact hf.symm
      · rfl
    have hAf : eval f (topASub P) = 0 := by rw [hcomp, ← eval_rename, hA_zero, map_zero]
    simp [hAf]
  -- Now `hA_zero : rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0`!
  -- Place `H = {u₁ = u₂}` as a Self-Pair on `Q₅` with `s = d.castSucc`, `t = d.succ`!
  set s : Fin 5 := d.castSucc
  set t : Fin 5 := d.succ
  have hst : s ≠ t := by dsimp only [s, t]; fin_decide
  set p : Fin 5 := s.succAbove a
  set q₁ : Fin 5 := s.succAbove b
  set q₂ : Fin 5 := s.succAbove c
  have hpq1 : p ≠ q₁ := fun heq ↦ hab (Fin.succAbove_right_injective heq)
  have hpq2 : p ≠ q₂ := fun heq ↦ hac (Fin.succAbove_right_injective heq)
  have hq : q₁ ≠ q₂ := fun heq ↦ hbc (Fin.succAbove_right_injective heq)
  have hdisj : ({p, q₁, q₂, s, t} : Finset (Fin 5)).card = 5 := by
    dsimp only [p, q₁, q₂, s, t]; fin_decide
  have ⟨_, _, hps, hpt, _, hq1s, hq1t, hq2s, hq2t, _⟩ := fin5_card5_pairs hdisj
  set e₁ : InitialVertex 4 := w2Init p q₁ hpq1
  set e₂ : InitialVertex 4 := w2Init p q₂ hpq2
  set φ : InitialVertex 4 → InitialVertex 4 := pairCollapse5 e₁ e₂
  -- Verify `φ ∘ lowerInitSub s = lowerInitSub s ∘ pairCollapse4 u₁ u₂` and same for `t`!
  have hu1_s : lowerInitSub s u₁ = e₁ := by dsimp only [e₁, u₁, p, q₁, s]; fin_decide
  have hu2_s : lowerInitSub s u₂ = e₂ := by dsimp only [e₂, u₂, p, q₂, s]; fin_decide
  have hu1_t : lowerInitSub t u₁ = e₁ := by dsimp only [e₁, u₁, p, q₁, s, t]; fin_decide
  have hu2_t : lowerInitSub t u₂ = e₂ := by dsimp only [e₂, u₂, p, q₂, s, t]; fin_decide
  have hφ_low_s : ∀ u : NonTop4, φ (lowerInitSub s u) = lowerInitSub s (pairCollapse4 u₁ u₂ u) := by
    intro u; dsimp only [φ, pairCollapse5, pairCollapse4]
    by_cases h2 : u = u₂
    · subst h2; rw [hu2_s, ite_eq_left rfl, ite_eq_left rfl, hu1_s]
    · have hne : lowerInitSub s u ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective s (heq.trans hu2_s.symm))
      rw [ite_eq_right hne, ite_eq_right h2]
  have hφ_low_t : ∀ u : NonTop4, φ (lowerInitSub t u) = lowerInitSub t (pairCollapse4 u₁ u₂ u) := by
    intro u; dsimp only [φ, pairCollapse5, pairCollapse4]
    by_cases h2 : u = u₂
    · subst h2; rw [hu2_t, ite_eq_left rfl, ite_eq_left rfl, hu1_t]
    · have hne : lowerInitSub t u ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective t (heq.trans hu2_t.symm))
      rw [ite_eq_right hne, ite_eq_right h2]
  have hd_st : dIdx s t = d := by dsimp only [s, t]; fin_decide
  have hd_ts : dIdx t s = d := by dsimp only [s, t]; fin_decide
  have hlow_A_ne (m : Fin 5) : rename φ (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
    by_cases hms : m = s
    · subst hms; intro h0
      have heq : (φ ∘ lowerInitSub s) = (lowerInitSub s ∘ pairCollapse4 u₁ u₂) := funext hφ_low_s
      rw [heq, ← rename_rename] at h0
      exact hA_zero (rename_injective _ (lowerInitSub_injective s) (by rw [h0, map_zero]))
    · by_cases hmt : m = t
      · subst hmt; intro h0
        have heq : (φ ∘ lowerInitSub t) = (lowerInitSub t ∘ pairCollapse4 u₁ u₂) := funext hφ_low_t
        rw [heq, ← rename_rename] at h0
        exact hA_zero (rename_injective _ (lowerInitSub_injective t) (by rw [h0, map_zero]))
      · have hmem : m = p ∨ m = q₁ ∨ m = q₂ := fin5_mem_of_card5_ne2 hdisj hms hmt
        intro h0
        exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
  -- `Z_s` and `Z_t` are independent of `edgeY5 s t hst` (which sits at `lagW3 d` in both `lower s` and `lower t`)!
  have hZst_indep (m : Fin 5) (a0 : InitialData 4 K) (val : K) :
      eval (update a0 (edgeY5 s t hst) val ∘ φ) (lowerB4 (polyFn P) m) *
        eval (a0 ∘ φ) (lowerA4 (polyFn P) m) =
      eval (a0 ∘ φ) (lowerB4 (polyFn P) m) *
        eval (update a0 (edgeY5 s t hst) val ∘ φ) (lowerA4 (polyFn P) m) := by
    by_cases hms : m = s
    · subst hms
      have hslot : lowerInitSub s ⟨lagW3 d, lagW3_ne_top4V d⟩ = edgeY5 s t hst := by
        fin_decide
      have hupd : ((update a0 (edgeY5 s t hst) val ∘ φ) ∘ lowerInitSub s) =
          update (a0 ∘ lowerInitSub s) ⟨lagW3 d, lagW3_ne_top4V d⟩ val ∘ pairCollapse4 u₁ u₂ := by
        funext u; dsimp only [Function.comp_apply]; rw [hφ_low_s u]
        by_cases hu : pairCollapse4 u₁ u₂ u = ⟨lagW3 d, lagW3_ne_top4V d⟩
        · rw [hu, hslot, update_self, update_self]
        · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective s (heq.trans hslot.symm)))]; rfl
      have hbase : ((a0 ∘ φ) ∘ lowerInitSub s) = (a0 ∘ lowerInitSub s) ∘ pairCollapse4 u₁ u₂ :=
        funext fun u ↦ by dsimp only [Function.comp_apply]; rw [hφ_low_s u]
      rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
        eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
      exact pair_indep_of_wronskianZeroOnPair h.multiAffine (by fin_decide)
        (by fin_decide) hW0 (a0 ∘ lowerInitSub s) val
    · by_cases hmt : m = t
      · subst hmt
        have hslot : lowerInitSub t ⟨lagW3 d, lagW3_ne_top4V d⟩ = edgeY5 s t hst := by
          fin_decide
        have hupd : ((update a0 (edgeY5 s t hst) val ∘ φ) ∘ lowerInitSub t) =
            update (a0 ∘ lowerInitSub t) ⟨lagW3 d, lagW3_ne_top4V d⟩ val ∘ pairCollapse4 u₁ u₂ := by
          funext u; dsimp only [Function.comp_apply]; rw [hφ_low_t u]
          by_cases hu : pairCollapse4 u₁ u₂ u = ⟨lagW3 d, lagW3_ne_top4V d⟩
          · rw [hu, hslot, update_self, update_self]
          · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective t (heq.trans hslot.symm)))]; rfl
        have hbase : ((a0 ∘ φ) ∘ lowerInitSub t) = (a0 ∘ lowerInitSub t) ∘ pairCollapse4 u₁ u₂ :=
          funext fun u ↦ by dsimp only [Function.comp_apply]; rw [hφ_low_t u]
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
        exact pair_indep_of_wronskianZeroOnPair h.multiAffine (by fin_decide)
          (by fin_decide) hW0 (a0 ∘ lowerInitSub t) val
      · have hcomp : ((update a0 (edgeY5 s t hst) val ∘ φ) ∘ lowerInitSub m) = ((a0 ∘ φ) ∘ lowerInitSub m) := by
          funext u; dsimp only [Function.comp_apply]
          refine update_of_ne ?_ _ _
          rw [ne_eq, pairCollapse5_w2_eq_edgeY5_iff]; exact edgeY5_not_in_lower hst hms hmt u
        rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
          eval_rename, eval_rename, eval_rename, eval_rename, hcomp]
  -- Helper: `(A(upper t), B(upper t)) ≠ (0, 0)` by `exists_upper_AB_ne_zero_of_sweep3` (3 unconstrained lowers `p, q₁, q₂`)!
  have ht_ne_p : t ≠ p := by fin_decide
  have hAB_t_ne : clearedCollapseUpper P φ t (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ t (topBSub P) ≠ 0 := by
    let k3 : Fin 3 → Fin 5 := ![p, q₁, q₂]
    have htp : t ≠ p := ht_ne_p
    have htq1 : t ≠ q₁ := by fin_decide
    have htq2 : t ≠ q₂ := by fin_decide
    let v3 : Fin 3 → InitialVertex 4 := ![edgeY5 t p htp, edgeY5 t q₁ htq1, edgeY5 t q₂ htq2]
    let ProdW : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      (∏ i : Fin 3, rename (φ ∘ lowerInitSub (k3 i))
        (wronskianSub P ⟨lagW3 (dIdx (k3 i) t), lagW3_ne_top4V _⟩))
    have hProdW_ne : ProdW ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      have hmem : k3 i = p ∨ k3 i = q₁ ∨ k3 i = q₂ := by fin_cases i <;> simp [k3]
      intro h0
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
    dsimp only [ProdW] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) m (Finset.mem_univ m)
      rwa [eval_rename] at hm
    have ha₀_W (i : Fin 3) : eval (a₀ ∘ φ ∘ lowerInitSub (k3 i))
        (wronskianSub P ⟨lagW3 (dIdx (k3 i) t), lagW3_ne_top4V _⟩) ≠ 0 := by
      have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
      rwa [eval_rename] at hi
    refine exists_upper_AB_ne_zero_of_sweep3 h φ t s hst k3
      (by fin_decide)
      (by intro i; fin_decide)
      (by intro i; fin_decide)
      v3 (by fin_decide)
      (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj ht_ne_p)
      (by intro i u hw; fin_cases i
          · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 htp u hw
          · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 htq1 u hw
          · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 htq2 u hw)
      (by intro i j hij u
          refine fin3_lt_cases (P := fun a b ↦ φ (lowerInitSub (k3 a) u) ≠ v3 b) ?_ ?_ ?_ i j hij
          · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := htq1) htp.symm hpq1 u
          · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := htq2) htp.symm hpq2 u
          · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := htq2) htq1.symm hq u)
      a₀ ha₀_low (fun i ↦ ?_)
    refine exists_nc_of_wronskian_at_slot h.multiAffine φ (k3 i) (v3 i)
      ⟨lagW3 (dIdx (k3 i) t), lagW3_ne_top4V _⟩ ?_ a₀ (ha₀_W i)
    intro u; fin_cases i
    · exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 htp u
    · exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 htq1 u
    · exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 htq2 u
  let G_t : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P φ t (topASub P) ≠ 0 then clearedCollapseUpper P φ t (topASub P)
    else clearedCollapseUpper P φ t (topBSub P)
  have hGt_ne : G_t ≠ 0 := by
    dsimp only [G_t]; split_ifs with h1
    · exact h1
    · exact hAB_t_ne.resolve_left h1
  have hAB_t_at (a0 : InitialData 4 K) (hG : eval a0 G_t ≠ 0)
      (hlow : ∀ m : Fin 5, eval (a0 ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
      eval (collapseUpperProf P φ a0 t) (topASub P) ≠ 0 ∨
      eval (collapseUpperProf P φ a0 t) (topBSub P) ≠ 0 := by
    have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
      degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
    have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
      degreeOf_restrictNonTop_le h.multiAffine u
    dsimp only [G_t] at hG; split_ifs at hG with h1
    · rw [eval_clearedCollapseUpper φ t _ hAdeg a0 hlow] at hG; exact Or.inl (right_ne_zero_of_mul hG)
    · rw [eval_clearedCollapseUpper φ t _ hBdeg a0 hlow] at hG; exact Or.inr (right_ne_zero_of_mul hG)
  -- STEP 1: Kill ALL 6 `bit_d = true` vars `{u_d, w_{ad}, w_{bd}, w_{cd}, y_b, y_c}` via `upper q₁` and `upper q₂`!
  -- Unified helper: for `q ∈ {q₁, q₂}` (let `q_other` be the other of `{q₁, q₂}`), any `v₀ : NonTop4`
  -- with `v₀.1 d = true` and `v₀ ∉ {u₁, u₂}` whose image in `lower s` and `lower t` avoids `φ '' (upper_lt q)`
  -- satisfies `WronskianZeroOnPair P u₁ u₂ v₀`!
  have hkill_bit_d_true (q q_other : Fin 5)
      (hqq : (q = q₁ ∧ q_other = q₂) ∨ (q = q₂ ∧ q_other = q₁))
      (v₀ : NonTop4) (hv0_d : v₀.1 d = true)
      (hv0_not_q : (lowerInitSub s v₀).1 q = false ∧ (lowerInitSub t v₀).1 q = false) :
      WronskianZeroOnPair P u₁ u₂ v₀ := by
    by_contra hW_v0
    have hq_ne_p : q ≠ p := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Ne.symm ‹_›
    have hq_ne_qo : q ≠ q_other := by rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hq; exact hq.symm]
    have hq_ne_s : q ≠ s := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide
    have hq_ne_t : q ≠ t := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide
    -- Locate the unique `< 4`-weight vertex `u_priv` of `upper q` where `edgeY5 s t hst` lands!
    have he_bit_q : (edgeY5 s t hst).1 q = true := by
      rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide
    let u_priv : NonTop4 := ⟨Fin.removeNth q (edgeY5 s t hst).1, by
      rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide⟩
    have hu_priv_ins : Fin.insertNth q true u_priv.1 = (edgeY5 s t hst).1 := by
      dsimp only [u_priv]; rw [← he_bit_q]; exact Fin.insertNth_self_removeNth q (edgeY5 s t hst).1
    have hu_priv_lt : Cube.weight (Fin.insertNth q true u_priv.1) < 4 := by
      rw [hu_priv_ins]; exact (edgeY5 s t hst).2
    -- Build 4-var triangular sweep on `upper q`: `0 ↦ s (lowerInitSub s v₀)`, `1 ↦ t (lowerInitSub t v₀)`,
    -- `2 ↦ p (edgeY5 q p)`, `3 ↦ q_other (edgeY5 q q_other)`!
    let k4 : Fin 4 → Fin 5 := ![s, t, p, q_other]
    obtain ⟨π, hπ_succ⟩ : ∃ π : Fin 4 ≃ Fin 4, ∀ i : Fin 4, q.succAbove (π i) = k4 i := by
      have hk_ne (r : Fin 4) : k4 r ≠ q := by
        fin_cases r <;> dsimp only [k4]
        · exact hq_ne_s.symm
        · exact hq_ne_t.symm
        · exact hq_ne_p.symm
        · exact hq_ne_qo.symm
      have hinj : Function.Injective (fun i : Fin 4 ↦ dIdx q (k4 i)) := by
        intro i j heq
        have heq' : k4 i = k4 j := dIdx_injective_on_ne (hk_ne i) (hk_ne j) heq
        fin_cases i <;> fin_cases j <;> dsimp only [k4] at heq' <;> first
        | rfl | exact absurd heq' (by rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_decide)
      refine ⟨Equiv.ofBijective (fun i : Fin 4 ↦ dIdx q (k4 i)) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, fun i ↦ ?_⟩
      exact succAbove_dIdx_b3 q (k4 i) (hk_ne i)
    let v4 : Fin 4 → InitialVertex 4 :=
      ![lowerInitSub s v₀, lowerInitSub t v₀, edgeY5 q p hq_ne_p, edgeY5 q q_other hq_ne_qo]
    -- Show `v₀ ≠ u₁, v₀ ≠ u₂` (since `u₁, u₂` have `bit_d = false` while `v₀` has `bit_d = true`!):
    have hv0_ne_u1 : v₀ ≠ u₁ := fun heq ↦ by
      have : u₁.1 d = false := by fin_decide
      exact (by decide : true ≠ false) (hv0_d.symm.trans ((congrArg (fun x : NonTop4 ↦ x.1 d) heq).trans this))
    have hv0_ne_u2 : v₀ ≠ u₂ := fun heq ↦ by
      have : u₂.1 d = false := by fin_decide
      exact (by decide : true ≠ false) (hv0_d.symm.trans ((congrArg (fun x : NonTop4 ↦ x.1 d) heq).trans this))
    -- Pick `a₀` avoiding `G_t`, `∏ lowerA4`, and the 4 Wronskians!
    let ProdW : MvPolynomial (InitialVertex 4) K :=
      G_t * (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      rename (φ ∘ lowerInitSub s) (wronskianSub P v₀) *
      rename (φ ∘ lowerInitSub t) (wronskianSub P v₀) *
      rename (φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p q), lagW3_ne_top4V _⟩) *
      rename (φ ∘ lowerInitSub q_other) (wronskianSub P ⟨lagW3 (dIdx q_other q), lagW3_ne_top4V _⟩)
    have hProdW_ne : ProdW ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGt_ne
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m)) ?_) ?_) ?_) ?_
      · intro h0; have heq : (φ ∘ lowerInitSub s) = (lowerInitSub s ∘ pairCollapse4 u₁ u₂) := funext hφ_low_s
        rw [heq, ← rename_rename] at h0
        exact hW_v0 (rename_injective _ (lowerInitSub_injective s) (by rw [h0, map_zero]))
      · intro h0; have heq : (φ ∘ lowerInitSub t) = (lowerInitSub t ∘ pairCollapse4 u₁ u₂) := funext hφ_low_t
        rw [heq, ← rename_rename] at h0
        exact hW_v0 (rename_injective _ (lowerInitSub_injective t) (by rw [h0, map_zero]))
      · intro h0
        exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj (Or.inl rfl)) (by rw [h0, map_zero]))
      · have hmem : q_other = p ∨ q_other = q₁ ∨ q_other = q₂ := by
          rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        intro h0
        exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
    dsimp only [ProdW] at ha₀
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_prod] at ha₀
    have ha₀_G : eval a₀ G_t ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).1).1).1
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).1).1).2) m (Finset.mem_univ m)
      rwa [eval_rename] at hm
    have ha₀_Ws : eval (a₀ ∘ φ ∘ lowerInitSub s) (wronskianSub P v₀) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).1).2
      rwa [eval_rename] at h1
    have ha₀_Wt : eval (a₀ ∘ φ ∘ lowerInitSub t) (wronskianSub P v₀) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).2
      rwa [eval_rename] at h1
    have ha₀_Wp : eval (a₀ ∘ φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p q), lagW3_ne_top4V _⟩) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2
      rwa [eval_rename] at h1
    have ha₀_Wqo : eval (a₀ ∘ φ ∘ lowerInitSub q_other) (wronskianSub P ⟨lagW3 (dIdx q_other q), lagW3_ne_top4V _⟩) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha₀).2
      rwa [eval_rename] at h1
    -- Show `wronskianSub P u_priv = 0` via `eval_zero_of_triangular_sweep` on `upper q`!
    have hbit_sv0_t : (lowerInitSub s v₀).1 t = true := by
      have hst_d : s.succAbove d = t := (by decide : ∀ x : Fin 4, x.castSucc.succAbove x = x.succ) d
      rw [← hst_d]; simp [lowerInitSub, lowerInit, hv0_d]
    have hbit_tv0_s : (lowerInitSub t v₀).1 s = true := by
      have hts_d : t.succAbove d = s := (by decide : ∀ x : Fin 4, x.succ.succAbove x = x.castSucc) d
      rw [← hts_d]; simp [lowerInitSub, lowerInit, hv0_d]
    have hφ_eq_sv0 (w : InitialVertex 4) : φ w = lowerInitSub s v₀ → w = lowerInitSub s v₀ := by
      dsimp only [φ, pairCollapse5]; split_ifs with h2
      · intro heq
        have h1 : (w2Init p q₁ hpq1).1 t = false := by simp [w2Init, hpt.symm, hq1t.symm]
        exact absurd (h1.symm.trans ((congrArg (fun x : InitialVertex 4 ↦ x.1 t) heq).trans hbit_sv0_t)) (by decide)
      · exact id
    have hφ_eq_tv0 (w : InitialVertex 4) : φ w = lowerInitSub t v₀ → w = lowerInitSub t v₀ := by
      dsimp only [φ, pairCollapse5]; split_ifs with h2
      · intro heq
        have h1 : (w2Init p q₁ hpq1).1 s = false := by simp [w2Init, hps.symm, hq1s.symm]
        exact absurd (h1.symm.trans ((congrArg (fun x : InitialVertex 4 ↦ x.1 s) heq).trans hbit_tv0_s)) (by decide)
      · exact id
    have hW_priv0 : wronskianSub P u_priv = 0 := by
      refine eval_zero_of_triangular_sweep h.multiAffine φ q π v4
        (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj hq_ne_p)
        ?_ ?_ ?_ G_t a₀ ha₀_G ha₀_low ?_ (wronskianSub P u_priv) ?_
      · -- `hv_inj`: `v4 0, v4 1, v4 2, v4 3` pairwise distinct
        have hqo_s : q_other ≠ s := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hqo_t : q_other ≠ t := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hqo_p : q_other ≠ p := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm ‹_›
        have hne_lt (i j : Fin 4) (hij : i < j) : v4 i ≠ v4 j := by
          refine fin4_lt_cases (P := fun a b ↦ v4 a ≠ v4 b) ?_ ?_ ?_ ?_ ?_ ?_ i j hij
          · intro heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 s) heq
            have h2 : (lowerInitSub s v₀).1 s = false := by simp [lowerInitSub, lowerInit]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans hbit_tv0_s))
          · intro heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 s) heq
            have h2 : (lowerInitSub s v₀).1 s = false := by simp [lowerInitSub, lowerInit]
            have h3 : (edgeY5 q p hq_ne_p).1 s = true := by simp [edgeY5_val, hq_ne_s.symm, hps.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          · intro heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 s) heq
            have h2 : (lowerInitSub s v₀).1 s = false := by simp [lowerInitSub, lowerInit]
            have h3 : (edgeY5 q q_other hq_ne_qo).1 s = true := by simp [edgeY5_val, hq_ne_s.symm, hqo_s.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          · intro heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 t) heq
            have h2 : (lowerInitSub t v₀).1 t = false := by simp [lowerInitSub, lowerInit]
            have h3 : (edgeY5 q p hq_ne_p).1 t = true := by simp [edgeY5_val, hq_ne_t.symm, hpt.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          · intro heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 t) heq
            have h2 : (lowerInitSub t v₀).1 t = false := by simp [lowerInitSub, lowerInit]
            have h3 : (edgeY5 q q_other hq_ne_qo).1 t = true := by simp [edgeY5_val, hq_ne_t.symm, hqo_t.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          · intro heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 p) heq
            have h2 : (edgeY5 q p hq_ne_p).1 p = false := by simp [edgeY5_val]
            have h3 : (edgeY5 q q_other hq_ne_qo).1 p = true := by simp [edgeY5_val, hq_ne_p.symm, hqo_p.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
        intro i j heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hne_lt i j hlt heq
        · exact hne_lt j i hgt heq.symm
      · -- `hv_not_up`: none of `v4 i` lies in `φ '' (upper_lt q)`
        intro i u hw
        match i with
        | 0 =>
          intro heq; have h0 := hφ_eq_sv0 _ heq
          have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 q) h0
          simp [hv0_not_q.1] at h1
        | 1 =>
          intro heq; have h0 := hφ_eq_tv0 _ heq
          have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 q) h0
          simp [hv0_not_q.2] at h1
        | 2 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hq_ne_p u hw
        | 3 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hq_ne_qo u hw
      · -- `hv_tri`: lower-triangularity `i < j → φ (lowerInitSub (q.succAbove (π i)) u) ≠ v4 j`
        have hqo_s : q_other ≠ s := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hqo_t : q_other ≠ t := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
        have hqo_p : q_other ≠ p := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm ‹_›
        intro i j hij u
        rw [hπ_succ i]
        refine fin4_lt_cases (P := fun a b ↦ φ (lowerInitSub (k4 a) u) ≠ v4 b) ?_ ?_ ?_ ?_ ?_ ?_ i j hij
        · intro heq; simp only [k4, v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            Matrix.head_cons, Matrix.tail_cons] at heq; have h0 := hφ_eq_tv0 _ heq
          have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 s) h0
          have h2 : (lowerInitSub s u).1 s = false := by simp [lowerInitSub, lowerInit]
          exact Bool.false_ne_true (h2.symm.trans (h1.trans hbit_tv0_s))
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_p) hq_ne_s.symm hps.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_qo) hq_ne_s.symm hqo_s.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_p) hq_ne_t.symm hpt.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_qo) hq_ne_t.symm hqo_t.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_qo) hq_ne_p.symm hqo_p.symm u
      · -- `hnc`: nonconstancy of `Z_{k4 i}` in `v4 i` at `a₀`
        intro i; rw [hπ_succ i]
        match i with
        | 0 =>
          refine exists_nc_of_wronskian_at_slot h.multiAffine φ s (lowerInitSub s v₀) v₀ ?_ a₀ ha₀_Ws
          intro u; rw [hφ_low_s u]; constructor
          · intro heq; have h1 := lowerInitSub_injective s heq
            dsimp only [pairCollapse4] at h1; split_ifs at h1 with hu2
            · exact absurd h1.symm hv0_ne_u1
            · exact h1
          · rintro rfl; dsimp only [pairCollapse4]; rw [ite_eq_right hv0_ne_u2]
        | 1 =>
          refine exists_nc_of_wronskian_at_slot h.multiAffine φ t (lowerInitSub t v₀) v₀ ?_ a₀ ha₀_Wt
          intro u; rw [hφ_low_t u]; constructor
          · intro heq; have h1 := lowerInitSub_injective t heq
            dsimp only [pairCollapse4] at h1; split_ifs at h1 with hu2
            · exact absurd h1.symm hv0_ne_u1
            · exact h1
          · rintro rfl; dsimp only [pairCollapse4]; rw [ite_eq_right hv0_ne_u2]
        | 2 =>
          exact exists_nc_of_wronskian_at_slot h.multiAffine φ p (edgeY5 q p hq_ne_p)
            ⟨lagW3 (dIdx p q), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hq_ne_p) a₀ ha₀_Wp
        | 3 =>
          exact exists_nc_of_wronskian_at_slot h.multiAffine φ q_other (edgeY5 q q_other hq_ne_qo)
            ⟨lagW3 (dIdx q_other q), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hq_ne_qo) a₀ ha₀_Wqo
      · -- `hvan`: `wronskianSub P u_priv` vanishes at `collapseUpperProf P φ a q` via `private_lt`!
        intro a0 ha0_G ha0_low
        refine wronskian_zero_at_collapseUpper_of_private_lt h φ (edgeY5 s t hst) u_priv
          hu_priv_lt ?_ ?_ ?_ hZst_indep a0 ha0_low (hAB_t_at a0 ha0_G ha0_low)
        · rw [pairCollapse5_w2_eq_edgeY5_iff]; exact Subtype.ext hu_priv_ins
        · intro u hw hne; rw [ne_eq, pairCollapse5_w2_eq_edgeY5_iff]; intro heq
          apply hne; apply Subtype.ext
          have h1 : Fin.insertNth (α := fun _ ↦ Bool) q true u.1 =
              Fin.insertNth (α := fun _ ↦ Bool) q true u_priv.1 :=
            (congrArg Subtype.val heq).trans hu_priv_ins.symm
          exact (Fin.removeNth_insertNth (α := fun _ ↦ Bool) q true u.1).symm.trans
            ((congrArg (Fin.removeNth q) h1).trans (Fin.removeNth_insertNth (α := fun _ ↦ Bool) q true u_priv.1))
        · intro u hw; rw [ne_eq, pairCollapse5_w2_eq_edgeY5_iff]; intro heq
          have h1 : (Fin.insertNth (α := fun _ ↦ Bool) t true u.1) t = true := by simp
          have h2 : (edgeY5 s t hst).1 t = false := by simp [edgeY5_val]
          exact (by decide : true ≠ false) (h1.symm.trans ((congrArg (fun w : InitialVertex 4 ↦ w.1 t) heq).trans h2))
    exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine u_priv hW_priv0
  -- Apply `hkill_bit_d_true` to kill `lagW3 b` (via `q = q₁`) and `lagW3 c` (via `q = q₂`),
  -- AND all 4 `{u_d, w_{ad}, w_{bd}, w_{cd}}`!
  have hW_yb : WronskianZeroOnPair P u₁ u₂ ⟨lagW3 b, lagW3_ne_top4V b⟩ :=
    hkill_bit_d_true q₁ q₂ (Or.inl ⟨rfl, rfl⟩) ⟨lagW3 b, lagW3_ne_top4V b⟩
      (by fin_decide) (by fin_decide)
  have hW_yc : WronskianZeroOnPair P u₁ u₂ ⟨lagW3 c, lagW3_ne_top4V c⟩ :=
    hkill_bit_d_true q₂ q₁ (Or.inr ⟨rfl, rfl⟩) ⟨lagW3 c, lagW3_ne_top4V c⟩
      (by fin_decide) (by fin_decide)
  -- STEP 2: Kill ALL 4 `bit_d = false` vars `{0000, w1Sub a, w1Sub b, w1Sub c}` via `upper t` vs `upper q₁`/`upper q₂`!
  have hkill_bit_d_false (q q_other : Fin 5)
      (hqq : (q = q₁ ∧ q_other = q₂) ∨ (q = q₂ ∧ q_other = q₁))
      (v₀ : NonTop4) (hv0_d : v₀.1 d = false) (hv0_wt : Cube.weight v₀.1 ≤ 1)
      (hv0_not_q : (lowerInitSub t v₀).1 q = false) :
      WronskianZeroOnPair P u₁ u₂ v₀ := by
    by_contra hW_v0
    have hq_ne_p : q ≠ p := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Ne.symm ‹_›
    have hq_ne_qo : q ≠ q_other := by rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hq; exact hq.symm]
    have hq_ne_s : q ≠ s := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide
    have hq_ne_t : q ≠ t := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide
    have ht_ne_q : t ≠ q := hq_ne_t.symm
    have ht_ne_qo : t ≠ q_other := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> fin_decide
    have hv0_ne_u1 : v₀ ≠ u₁ := fun heq ↦ by
      have : Cube.weight u₁.1 = 2 := by fin_decide
      rw [heq] at hv0_wt; omega
    have hv0_ne_u2 : v₀ ≠ u₂ := fun heq ↦ by
      have : Cube.weight u₂.1 = 2 := by fin_decide
      rw [heq] at hv0_wt; omega
    -- First show `(A(upper q), B(upper q)) ≠ (0, 0)` by `exists_upper_AB_ne_zero_of_sweep3`
    -- with `k_skip = s`, `k3 = ![t, p, q_other]`, `v3 = ![lowerInitSub t v₀, edgeY5 q p, edgeY5 q q_other]`!
    have hAB_q_ne : clearedCollapseUpper P φ q (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ q (topBSub P) ≠ 0 := by
      let k3 : Fin 3 → Fin 5 := ![t, p, q_other]
      let v3 : Fin 3 → InitialVertex 4 := ![lowerInitSub t v₀, edgeY5 q p hq_ne_p, edgeY5 q q_other hq_ne_qo]
      let ProdW : MvPolynomial (InitialVertex 4) K :=
        (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
        rename (φ ∘ lowerInitSub t) (wronskianSub P v₀) *
        rename (φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p q), lagW3_ne_top4V _⟩) *
        rename (φ ∘ lowerInitSub q_other) (wronskianSub P ⟨lagW3 (dIdx q_other q), lagW3_ne_top4V _⟩)
      have hProdW_ne : ProdW ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m) ?_) ?_) ?_
        · intro h0; have heq : (φ ∘ lowerInitSub t) = (lowerInitSub t ∘ pairCollapse4 u₁ u₂) := funext hφ_low_t
          rw [heq, ← rename_rename] at h0
          exact hW_v0 (rename_injective _ (lowerInitSub_injective t) (by rw [h0, map_zero]))
        · intro h0
          exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
            (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj (Or.inl rfl)) (by rw [h0, map_zero]))
        · have hmem : q_other = p ∨ q_other = q₁ ∨ q_other = q₂ := by
            rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
          intro h0
          exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
            (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
      dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_mul, map_prod] at ha₀
      have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
        have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ha₀).1).1).1) m (Finset.mem_univ m)
        rwa [eval_rename] at hm
      have ha₀_Wt : eval (a₀ ∘ φ ∘ lowerInitSub t) (wronskianSub P v₀) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).2
        rwa [eval_rename] at h1
      have ha₀_Wp : eval (a₀ ∘ φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p q), lagW3_ne_top4V _⟩) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2
        rwa [eval_rename] at h1
      have ha₀_Wqo : eval (a₀ ∘ φ ∘ lowerInitSub q_other) (wronskianSub P ⟨lagW3 (dIdx q_other q), lagW3_ne_top4V _⟩) ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp ha₀).2
        rwa [eval_rename] at h1
      have hφ_eq_tv0 (w : InitialVertex 4) : φ w = lowerInitSub t v₀ → w = lowerInitSub t v₀ := by
        dsimp only [φ, pairCollapse5]; split_ifs with h2
        · intro heq
          have hw1 := w2Init_weight_eq p q₁ hpq1
          have hw2 := lowerInitSub_weight t v₀
          dsimp only [e₁] at heq; rw [heq, hw2] at hw1; omega
        · exact id
      refine exists_upper_AB_ne_zero_of_sweep3 h φ q s hq_ne_s.symm k3
        (by rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_decide)
        (by intro i; rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_decide)
        (by intro i; rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_decide)
        v3 (by
          have hqo_p : q_other ≠ p := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm ‹_›
          have hne_lt (i j : Fin 3) (hij : i < j) : v3 i ≠ v3 j := by
            refine fin3_lt_cases (P := fun a b ↦ v3 a ≠ v3 b) ?_ ?_ ?_ i j hij
            · intro heq; simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                Matrix.head_cons, Matrix.tail_cons] at heq
              have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
              rw [lowerInitSub_weight, edgeY5_weight_eq] at h1; omega
            · intro heq; simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                Matrix.head_cons, Matrix.tail_cons] at heq
              have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
              rw [lowerInitSub_weight, edgeY5_weight_eq] at h1; omega
            · intro heq; simp only [v3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
                Matrix.head_cons, Matrix.tail_cons] at heq
              have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 p) heq
              have h2 : (edgeY5 q p hq_ne_p).1 p = false := by simp [edgeY5_val]
              have h3 : (edgeY5 q q_other hq_ne_qo).1 p = true := by simp [edgeY5_val, hq_ne_p.symm, hqo_p.symm]
              exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          intro i j heq; by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hne_lt i j hlt heq
          · exact hne_lt j i hgt heq.symm)
        (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj hq_ne_p)
        (by intro i u hw
            match i with
            | 0 =>
              intro heq; have h0 := hφ_eq_tv0 _ heq
              have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 q) h0
              simp [hv0_not_q] at h1
            | 1 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hq_ne_p u hw
            | 2 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hq_ne_qo u hw)
        (by have hqo_p : q_other ≠ p := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm ‹_›
            intro i j hij u
            refine fin3_lt_cases (P := fun a b ↦ φ (lowerInitSub (k3 a) u) ≠ v3 b) ?_ ?_ ?_ i j hij
            · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_p) ht_ne_q hpt.symm u
            · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_qo) ht_ne_q ht_ne_qo u
            · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hq_ne_qo) hq_ne_p.symm hqo_p.symm u)
        a₀ ha₀_low (fun i ↦ ?_)
      match i with
      | 0 =>
        refine exists_nc_of_wronskian_at_slot h.multiAffine φ t (lowerInitSub t v₀) v₀ ?_ a₀ ha₀_Wt
        intro u; rw [hφ_low_t u]; constructor
        · intro heq; have h1 := lowerInitSub_injective t heq
          dsimp only [pairCollapse4] at h1; split_ifs at h1 with hu2
          · exact absurd h1.symm hv0_ne_u1
          · exact h1
        · rintro rfl; dsimp only [pairCollapse4]; rw [ite_eq_right hv0_ne_u2]
      | 1 =>
        exact exists_nc_of_wronskian_at_slot h.multiAffine φ p (edgeY5 q p hq_ne_p)
          ⟨lagW3 (dIdx p q), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hq_ne_p) a₀ ha₀_Wp
      | 2 =>
        exact exists_nc_of_wronskian_at_slot h.multiAffine φ q_other (edgeY5 q q_other hq_ne_qo)
          ⟨lagW3 (dIdx q_other q), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hq_ne_qo) a₀ ha₀_Wqo
    let G_q : MvPolynomial (InitialVertex 4) K :=
      if clearedCollapseUpper P φ q (topASub P) ≠ 0 then clearedCollapseUpper P φ q (topASub P)
      else clearedCollapseUpper P φ q (topBSub P)
    have hGq_ne : G_q ≠ 0 := by
      dsimp only [G_q]; split_ifs with h1
      · exact h1
      · exact hAB_q_ne.resolve_left h1
    -- Now apply `wronskian_zero_at_collapseUpper_of_edgeY5` on `r₁ = t, r₂ = q`!
    -- Since `dIdx t q = b` (when `q = q₁`) or `c` (when `q = q₂`), `Z_t` is independent of `edgeY5 t q`!
    have hZ_t_indep_tq (a0 : InitialData 4 K) (val : K) :
        eval (update a0 (edgeY5 t q ht_ne_q) val ∘ φ) (lowerB4 (polyFn P) t) *
          eval (a0 ∘ φ) (lowerA4 (polyFn P) t) =
        eval (a0 ∘ φ) (lowerB4 (polyFn P) t) *
          eval (update a0 (edgeY5 t q ht_ne_q) val ∘ φ) (lowerA4 (polyFn P) t) := by
      have hslot : lowerInitSub t ⟨lagW3 (dIdx t q), lagW3_ne_top4V _⟩ = edgeY5 t q ht_ne_q := by
        rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_decide
      have hupd : ((update a0 (edgeY5 t q ht_ne_q) val ∘ φ) ∘ lowerInitSub t) =
          update (a0 ∘ lowerInitSub t) ⟨lagW3 (dIdx t q), lagW3_ne_top4V _⟩ val ∘ pairCollapse4 u₁ u₂ := by
        funext u; dsimp only [Function.comp_apply]; rw [hφ_low_t u]
        by_cases hu : pairCollapse4 u₁ u₂ u = ⟨lagW3 (dIdx t q), lagW3_ne_top4V _⟩
        · rw [hu, hslot, update_self, update_self]
        · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective t (heq.trans hslot.symm)))]; rfl
      have hbase : ((a0 ∘ φ) ∘ lowerInitSub t) = (a0 ∘ lowerInitSub t) ∘ pairCollapse4 u₁ u₂ :=
        funext fun u ↦ by dsimp only [Function.comp_apply]; rw [hφ_low_t u]
      rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
        eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
      have hW_slot : WronskianZeroOnPair P u₁ u₂ ⟨lagW3 (dIdx t q), lagW3_ne_top4V _⟩ := by
        rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have heq : dIdx t q₁ = b := by fin_decide
          simpa only [heq] using hW_yb
        · have heq : dIdx t q₂ = c := by fin_decide
          simpa only [heq] using hW_yc
      exact pair_indep_of_wronskianZeroOnPair h.multiAffine
        (by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide)
        (by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> fin_decide)
        hW_slot (a0 ∘ lowerInitSub t) val
    -- Sweep `upper t` with 4-var triangular sweep `0 ↦ s (lowerInitSub s v₀)`,
    -- `1 ↦ p (edgeY5 t p)`, `2 ↦ q (edgeY5 t q)`, `3 ↦ q_other (edgeY5 t q_other)`!
    let k4 : Fin 4 → Fin 5 := ![s, p, q, q_other]
    obtain ⟨π, hπ_succ⟩ : ∃ π : Fin 4 ≃ Fin 4, ∀ i : Fin 4, t.succAbove (π i) = k4 i := by
      have hk_ne (r : Fin 4) : k4 r ≠ t := by
        fin_cases r <;> dsimp only [k4]
        · exact hst
        · exact ht_ne_p.symm
        · exact ht_ne_q.symm
        · exact ht_ne_qo.symm
      have hinj : Function.Injective (fun i : Fin 4 ↦ dIdx t (k4 i)) := by
        intro i j heq
        have heq' : k4 i = k4 j := dIdx_injective_on_ne (hk_ne i) (hk_ne j) heq
        fin_cases i <;> fin_cases j <;> dsimp only [k4] at heq' <;> first
        | rfl | exact absurd heq' (by rcases hqq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_decide)
      refine ⟨Equiv.ofBijective (fun i : Fin 4 ↦ dIdx t (k4 i)) ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩, fun i ↦ ?_⟩
      exact succAbove_dIdx_b3 t (k4 i) (hk_ne i)
    let v4 : Fin 4 → InitialVertex 4 :=
      ![lowerInitSub s v₀, edgeY5 t p ht_ne_p, edgeY5 t q ht_ne_q, edgeY5 t q_other ht_ne_qo]
    let Gopen : MvPolynomial (InitialVertex 4) K :=
      G_q * rename (φ ∘ lowerInitSub q) (wronskianSub P ⟨lagW3 (dIdx q t), lagW3_ne_top4V _⟩)
    have hGopen_ne : Gopen ≠ 0 := by
      refine mul_ne_zero hGq_ne ?_
      have hmem : q = p ∨ q = q₁ ∨ q = q₂ := by rcases hqq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      intro h0
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
    let ProdW : MvPolynomial (InitialVertex 4) K :=
      Gopen * (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      rename (φ ∘ lowerInitSub s) (wronskianSub P v₀) *
      rename (φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p t), lagW3_ne_top4V _⟩) *
      rename (φ ∘ lowerInitSub q_other) (wronskianSub P ⟨lagW3 (dIdx q_other t), lagW3_ne_top4V _⟩)
    have hProdW_ne : ProdW ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hGopen_ne
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m)) ?_) ?_) ?_
      · intro h0; have heq : (φ ∘ lowerInitSub s) = (lowerInitSub s ∘ pairCollapse4 u₁ u₂) := funext hφ_low_s
        rw [heq, ← rename_rename] at h0
        exact hW_v0 (rename_injective _ (lowerInitSub_injective s) (by rw [h0, map_zero]))
      · intro h0
        exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj (Or.inl rfl)) (by rw [h0, map_zero]))
      · have hmem : q_other = p ∨ q_other = q₁ ∨ q_other = q₂ := by
          rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
        intro h0
        exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
    dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_mul, map_mul, map_prod] at ha₀
    have ha₀_G : eval a₀ Gopen ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).1).1
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).1).2) m (Finset.mem_univ m)
      rwa [eval_rename] at hm
    have ha₀_Ws : eval (a₀ ∘ φ ∘ lowerInitSub s) (wronskianSub P v₀) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1).2
      rwa [eval_rename] at h1
    have ha₀_Wp : eval (a₀ ∘ φ ∘ lowerInitSub p) (wronskianSub P ⟨lagW3 (dIdx p t), lagW3_ne_top4V _⟩) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2
      rwa [eval_rename] at h1
    have ha₀_Wqo : eval (a₀ ∘ φ ∘ lowerInitSub q_other) (wronskianSub P ⟨lagW3 (dIdx q_other t), lagW3_ne_top4V _⟩) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha₀).2
      rwa [eval_rename] at h1
    have ha₀_Wq : eval (a₀ ∘ φ ∘ lowerInitSub q) (wronskianSub P ⟨lagW3 (dIdx q t), lagW3_ne_top4V _⟩) ≠ 0 := by
      dsimp only [Gopen] at ha₀_G; rw [map_mul, eval_rename] at ha₀_G
      exact (mul_ne_zero_iff.mp ha₀_G).2
    have hφ_eq_sv0 (w : InitialVertex 4) : φ w = lowerInitSub s v₀ → w = lowerInitSub s v₀ := by
      dsimp only [φ, pairCollapse5]; split_ifs with h2
      · intro heq
        have hw1 := w2Init_weight_eq p q₁ hpq1
        have hw2 := lowerInitSub_weight s v₀
        dsimp only [e₁] at heq; rw [heq, hw2] at hw1; omega
      · exact id
    have hbit_sv0_t : (lowerInitSub s v₀).1 t = false := by
      have hst_d : s.succAbove d = t := (by decide : ∀ x : Fin 4, x.castSucc.succAbove x = x.succ) d
      rw [← hst_d]; simp [lowerInitSub, lowerInit, hv0_d]
    have hW_tq0 : wronskianSub P ⟨lagW3 (dIdx t q), lagW3_ne_top4V _⟩ = 0 := by
      have hqo_s : q_other ≠ s := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
      have hqo_p : q_other ≠ p := by rcases hqq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact Ne.symm ‹_›
      refine eval_zero_of_triangular_sweep h.multiAffine φ t π v4
        (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj ht_ne_p)
        ?_ ?_ ?_ Gopen a₀ ha₀_G ha₀_low ?_ (wronskianSub P ⟨lagW3 (dIdx t q), lagW3_ne_top4V _⟩) ?_
      · have hne_lt (i j : Fin 4) (hij : i < j) : v4 i ≠ v4 j := by
          refine fin4_lt_cases (P := fun a b ↦ v4 a ≠ v4 b) ?_ ?_ ?_ ?_ ?_ ?_ i j hij
          · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Matrix.head_cons, Matrix.tail_cons] at heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
            rw [lowerInitSub_weight, edgeY5_weight_eq] at h1; omega
          · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Matrix.head_cons, Matrix.tail_cons] at heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
            rw [lowerInitSub_weight, edgeY5_weight_eq] at h1; omega
          · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Matrix.head_cons, Matrix.tail_cons] at heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ Cube.weight x.1) heq
            rw [lowerInitSub_weight, edgeY5_weight_eq] at h1; omega
          · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Matrix.head_cons, Matrix.tail_cons] at heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 p) heq
            have h2 : (edgeY5 t p ht_ne_p).1 p = false := by simp [edgeY5_val]
            have h3 : (edgeY5 t q ht_ne_q).1 p = true := by simp [edgeY5_val, ht_ne_p.symm, hq_ne_p.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Matrix.head_cons, Matrix.tail_cons] at heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 p) heq
            have h2 : (edgeY5 t p ht_ne_p).1 p = false := by simp [edgeY5_val]
            have h3 : (edgeY5 t q_other ht_ne_qo).1 p = true := by simp [edgeY5_val, ht_ne_p.symm, hqo_p.symm]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
          · intro heq; simp only [v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
              Matrix.head_cons, Matrix.tail_cons] at heq
            have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 q) heq
            have h2 : (edgeY5 t q ht_ne_q).1 q = false := by simp [edgeY5_val]
            have h3 : (edgeY5 t q_other ht_ne_qo).1 q = true := by simp [edgeY5_val, ht_ne_q.symm, hq_ne_qo]
            exact Bool.false_ne_true (h2.symm.trans (h1.trans h3))
        intro i j heq; by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hne_lt i j hlt heq
        · exact hne_lt j i hgt heq.symm
      · intro i u hw
        match i with
        | 0 =>
          intro heq; have h0 := hφ_eq_sv0 _ heq
          have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 t) h0
          simp [hbit_sv0_t] at h1
        | 1 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 ht_ne_p u hw
        | 2 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 ht_ne_q u hw
        | 3 => exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 ht_ne_qo u hw
      · intro i j hij u; rw [hπ_succ i]
        refine fin4_lt_cases (P := fun a b ↦ φ (lowerInitSub (k4 a) u) ≠ v4 b) ?_ ?_ ?_ ?_ ?_ ?_ i j hij
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := ht_ne_p) hst hps.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := ht_ne_q) hst hq_ne_s.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := ht_ne_qo) hst hqo_s.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := ht_ne_q) hpt hq_ne_p.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := ht_ne_qo) hpt hqo_p.symm u
        · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := ht_ne_qo) hq_ne_t hq_ne_qo u
      · intro i; rw [hπ_succ i]
        match i with
        | 0 =>
          refine exists_nc_of_wronskian_at_slot h.multiAffine φ s (lowerInitSub s v₀) v₀ ?_ a₀ ha₀_Ws
          intro u; rw [hφ_low_s u]; constructor
          · intro heq; have h1 := lowerInitSub_injective s heq
            dsimp only [pairCollapse4] at h1; split_ifs at h1 with hu2
            · exact absurd h1.symm hv0_ne_u1
            · exact h1
          · rintro rfl; dsimp only [pairCollapse4]; rw [ite_eq_right hv0_ne_u2]
        | 1 =>
          exact exists_nc_of_wronskian_at_slot h.multiAffine φ p (edgeY5 t p ht_ne_p)
            ⟨lagW3 (dIdx p t), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 ht_ne_p) a₀ ha₀_Wp
        | 2 =>
          exact exists_nc_of_wronskian_at_slot h.multiAffine φ q (edgeY5 t q ht_ne_q)
            ⟨lagW3 (dIdx q t), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 ht_ne_q) a₀ ha₀_Wq
        | 3 =>
          exact exists_nc_of_wronskian_at_slot h.multiAffine φ q_other (edgeY5 t q_other ht_ne_qo)
            ⟨lagW3 (dIdx q_other t), lagW3_ne_top4V _⟩ (pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 ht_ne_qo) a₀ ha₀_Wqo
      · intro a0 ha0_G ha0_low
        dsimp only [Gopen] at ha0_G; rw [map_mul, eval_rename] at ha0_G
        have hGq_a : eval a0 G_q ≠ 0 := (mul_ne_zero_iff.mp ha0_G).1
        have hWq_a : eval (a0 ∘ φ ∘ lowerInitSub q) (wronskianSub P ⟨lagW3 (dIdx q t), lagW3_ne_top4V _⟩) ≠ 0 :=
          (mul_ne_zero_iff.mp ha0_G).2
        have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
          degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
        have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
          degreeOf_restrictNonTop_le h.multiAffine u
        have hABq_a : eval (collapseUpperProf P φ a0 q) (topASub P) ≠ 0 ∨
            eval (collapseUpperProf P φ a0 q) (topBSub P) ≠ 0 := by
          dsimp only [G_q] at hGq_a; split_ifs at hGq_a with h1
          · rw [eval_clearedCollapseUpper φ q _ hAdeg a0 ha0_low] at hGq_a; exact Or.inl (right_ne_zero_of_mul hGq_a)
          · rw [eval_clearedCollapseUpper φ q _ hBdeg a0 ha0_low] at hGq_a; exact Or.inr (right_ne_zero_of_mul hGq_a)
        exact wronskian_zero_at_collapseUpper_of_edgeY5 h φ ht_ne_q
          (pairCollapse5_w2_eq_edgeY5_iff hpq1 hpq2 ht_ne_q) hZ_t_indep_tq a0 ha0_low hWq_a hABq_a
    exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_tq0
  -- Collect ALL 12 variables outside `S = {w2Sub a b, w2Sub b c, lagW3 a}` and apply `ratio_depends_only_on_subset`!
  let S : Finset NonTop4 := {u₁, w2Sub b c hbc, ⟨lagW3 a, lagW3_ne_top4V a⟩}
  have hall_indep (j : NonTop4) (hj : j ∉ S) (f : NonTop4 → K) (val : K) :
      eval (update f j val) (rename (pairCollapse4 u₁ u₂) (topASub P)) *
        eval f (rename (pairCollapse4 u₁ u₂) (topBSub P)) =
      eval (update f j val) (rename (pairCollapse4 u₁ u₂) (topBSub P)) *
        eval f (rename (pairCollapse4 u₁ u₂) (topASub P)) := by
    rw [eval_rename, eval_rename, eval_rename, eval_rename]
    by_cases hju2 : j = u₂
    · subst hju2
      have hcomp : (update f u₂ val ∘ pairCollapse4 u₁ u₂) = (f ∘ pairCollapse4 u₁ u₂) := by
        funext w; dsimp only [Function.comp_apply, pairCollapse4]
        split_ifs with hw
        · exact update_of_ne (by fin_decide) _ _
        · exact update_of_ne hw _ _
      rw [hcomp]; exact mul_comm _ _
    · have hju1 : j ≠ u₁ := fun heq ↦ hj (by simp [S, heq])
      have hWj : WronskianZeroOnPair P u₁ u₂ j := by
        by_cases hjd : j.1 d = true
        · by_cases hjq1 : (lowerInitSub s j).1 q₁ = false ∧ (lowerInitSub t j).1 q₁ = false
          · exact hkill_bit_d_true q₁ q₂ (Or.inl ⟨rfl, rfl⟩) j hjd hjq1
          · have hjq2 : (lowerInitSub s j).1 q₂ = false ∧ (lowerInitSub t j).1 q₂ = false := by
              have hne_ya : j ≠ ⟨lagW3 a, lagW3_ne_top4V a⟩ := fun heq ↦ hj (by simp [S, heq])
              fin_decide
            exact hkill_bit_d_true q₂ q₁ (Or.inr ⟨rfl, rfl⟩) j hjd hjq2
        · have hjd' : j.1 d = false := Bool.eq_false_iff.mpr hjd
          by_cases hwt1 : Cube.weight j.1 ≤ 1
          · by_cases hjq1 : (lowerInitSub t j).1 q₁ = false
            · exact hkill_bit_d_false q₁ q₂ (Or.inl ⟨rfl, rfl⟩) j hjd' hwt1 hjq1
            · have hjq2 : (lowerInitSub t j).1 q₂ = false := by
                fin_decide
              exact hkill_bit_d_false q₂ q₁ (Or.inr ⟨rfl, rfl⟩) j hjd' hwt1 hjq2
          · have hjeq : j = ⟨lagW3 d, lagW3_ne_top4V d⟩ := by
              dsimp only [u₁, u₂] at hju1 hju2
              have hne_bc : j ≠ w2Sub b c hbc := fun heq ↦ hj (by simp [S, heq])
              fin_decide
            rw [hjeq]; exact hW0
      have hp := pair_indep_of_wronskianZeroOnPair h.multiAffine hju1 hju2 hWj f val
      linear_combination -hp
  obtain ⟨R_A, R_B, hRA_ne, hRA_deg, hRB_deg, heq⟩ :=
    ratio_depends_only_on_subset hA_zero S hall_indep
  refine ⟨R_A, R_B, Or.inl hRA_ne, fun v hv ↦ ⟨hRA_deg v hv, hRB_deg v hv⟩, fun f hf ↦ ?_⟩
  have hcomp : f = f ∘ pairCollapse4 u₁ u₂ := by
    funext w; dsimp only [Function.comp_apply, pairCollapse4]; split_ifs with hw
    · subst hw; exact hf.symm
    · rfl
  have hev := congrArg (MvPolynomial.eval f) heq
  rw [map_mul, map_mul, eval_rename, eval_rename, ← hcomp] at hev
  exact hev

set_option maxHeartbeats 800000 in
/-- **Component-1 Propagation (`wronskian_zero_propagate_pair`):**
For ANY 5 distinct `p, q₁, q₂, r₁, r₂ : Fin 5`, let `(u₁, u₂)` and `(v₁, v₂)` be the induced `W₂`-pairs
in `lower r₁` and `lower r₂` of `(w2Init p q₁, w2Init p q₂)`. If `topASub P ≠ 0` on `{u₁ = u₂}` and
`WronskianZeroOnPair P u₁ u₂ ⟨lagW3 (dIdx r₁ r₂), _⟩`, then `WronskianZeroOnPair P v₁ v₂ ⟨lagW3 (dIdx r₂ r₁), _⟩`! -/
theorem wronskian_zero_propagate_pair [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) {p q₁ q₂ r₁ r₂ : Fin 5}
    (hpq1 : p ≠ q₁) (hpq2 : p ≠ q₂) (hq : q₁ ≠ q₂) (hr : r₁ ≠ r₂)
    (hdisj : ({p, q₁, q₂, r₁, r₂} : Finset (Fin 5)).card = 5)
    {u₁ u₂ v₁ v₂ : NonTop4}
    (hu1 : lowerInitSub r₁ u₁ = w2Init p q₁ hpq1) (hu2 : lowerInitSub r₁ u₂ = w2Init p q₂ hpq2)
    (hv1 : lowerInitSub r₂ v₁ = w2Init p q₁ hpq1) (hv2 : lowerInitSub r₂ v₂ = w2Init p q₂ hpq2)
    (hA_u : rename (pairCollapse4 u₁ u₂) (topASub P) ≠ 0)
    (hW_u : WronskianZeroOnPair P u₁ u₂ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩) :
    WronskianZeroOnPair P v₁ v₂ ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩ := by
  letI := Classical.decEq (MvPolynomial (InitialVertex 4) K)
  have ⟨_, _, hpr1, hpr2, _, hq1r1, hq1r2, hq2r1, hq2r2, _⟩ := fin5_card5_pairs hdisj
  -- Case 1: `topASub P = 0` on `{v₁ = v₂}` -> automatic!
  by_cases hA_v : rename (pairCollapse4 v₁ v₂) (topASub P) = 0
  · exact wronskianZeroOnPair_of_topA_zero h.multiAffine
      (by intro heq; have h1 := congrArg (lowerInitSub r₂) heq; rw [hv1] at h1
          have : Cube.weight (lowerInitSub r₂ ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩).1 = 3 := by
            fin_decide
          have h2 : Cube.weight (w2Init p q₁ hpq1).1 = 2 := by fin_decide
          rw [h1] at this; omega)
      (by intro heq; have h1 := congrArg (lowerInitSub r₂) heq; rw [hv2] at h1
          have : Cube.weight (lowerInitSub r₂ ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩).1 = 3 := by
            fin_decide
          have h2 : Cube.weight (w2Init p q₂ hpq2).1 = 2 := by fin_decide
          rw [h1] at this; omega) hA_v
  -- Case 2: `topASub P ≠ 0` on `{v₁ = v₂}` -> suppose `¬ WronskianZeroOnPair` on `{v₁ = v₂}` for contradiction!
  by_contra hW_v
  set e₁ := w2Init p q₁ hpq1
  set e₂ := w2Init p q₂ hpq2
  set φ : InitialVertex 4 → InitialVertex 4 := pairCollapse5 e₁ e₂
  have hφ_low_r1 (u : NonTop4) : φ (lowerInitSub r₁ u) = lowerInitSub r₁ (pairCollapse4 u₁ u₂ u) := by
    dsimp only [φ, pairCollapse5, pairCollapse4]
    by_cases h2 : u = u₂
    · subst h2; rw [hu2, ite_eq_left rfl, ite_eq_left rfl, hu1]
    · have hne : lowerInitSub r₁ u ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective r₁ (heq.trans hu2.symm))
      rw [ite_eq_right hne, ite_eq_right h2]
  have hφ_low_r2 (v : NonTop4) : φ (lowerInitSub r₂ v) = lowerInitSub r₂ (pairCollapse4 v₁ v₂ v) := by
    dsimp only [φ, pairCollapse5, pairCollapse4]
    by_cases h2 : v = v₂
    · subst h2; rw [hv2, ite_eq_left rfl, ite_eq_left rfl, hv1]
    · have hne : lowerInitSub r₂ v ≠ e₂ := fun heq ↦ h2 (lowerInitSub_injective r₂ (heq.trans hv2.symm))
      rw [ite_eq_right hne, ite_eq_right h2]
  have hlow_A_ne (m : Fin 5) : rename φ (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [lowerA4_eq_rename_topASub h.multiAffine, rename_rename]
    by_cases hm1 : m = r₁
    · rcases hm1.symm with rfl; intro h0
      rw [show (φ ∘ lowerInitSub r₁) = (lowerInitSub r₁ ∘ pairCollapse4 u₁ u₂) from funext hφ_low_r1,
        ← rename_rename] at h0
      exact hA_u (rename_injective _ (lowerInitSub_injective r₁) (by rw [h0, map_zero]))
    · by_cases hm2 : m = r₂
      · rcases hm2.symm with rfl; intro h0
        rw [show (φ ∘ lowerInitSub r₂) = (lowerInitSub r₂ ∘ pairCollapse4 v₁ v₂) from funext hφ_low_r2,
          ← rename_rename] at h0
        exact hA_v (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
      · have hmem : m = p ∨ m = q₁ ∨ m = q₂ := fin5_mem_of_card5_ne2 hdisj hm1 hm2
        intro h0
        exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
          (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
  -- `(A(upper r₂), B(upper r₂)) ≠ (0, 0)` by `exists_upper_AB_ne_zero_of_sweep3` using unconstrained `p, q₁, q₂`!
  have hr2_ne_p : r₂ ≠ p := hpr2.symm
  have hr2_ne_q1 : r₂ ≠ q₁ := hq1r2.symm
  have hr2_ne_q2 : r₂ ≠ q₂ := hq2r2.symm
  have hr1_ne_p : r₁ ≠ p := hpr1.symm
  have hAB_r2_ne : clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ r₂ (topBSub P) ≠ 0 := by
    let k3 : Fin 3 → Fin 5 := ![p, q₁, q₂]
    let v3 : Fin 3 → InitialVertex 4 := ![edgeY5 r₂ p hr2_ne_p, edgeY5 r₂ q₁ hr2_ne_q1, edgeY5 r₂ q₂ hr2_ne_q2]
    let ProdW : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      (∏ i : Fin 3, rename (φ ∘ lowerInitSub (k3 i))
        (wronskianSub P ⟨lagW3 (dIdx (k3 i) r₂), lagW3_ne_top4V _⟩))
    have hProdW_ne : ProdW ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m)
        (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
      have hmem : k3 i = p ∨ k3 i = q₁ ∨ k3 i = q₂ := by fin_cases i <;> simp [k3]
      intro h0
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
    dsimp only [ProdW] at ha₀; rw [map_mul, map_prod, map_prod] at ha₀
    have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1) m (Finset.mem_univ m)
      rwa [eval_rename] at hm
    have ha₀_W (i : Fin 3) : eval (a₀ ∘ φ ∘ lowerInitSub (k3 i))
        (wronskianSub P ⟨lagW3 (dIdx (k3 i) r₂), lagW3_ne_top4V _⟩) ≠ 0 := by
      have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
      rwa [eval_rename] at hi
    refine exists_upper_AB_ne_zero_of_sweep3 h φ r₂ r₁ hr k3
      (by fin_decide)
      (by intro i; fin_decide)
      (by intro i; fin_decide)
      v3 (by fin_decide)
      (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj hr2_ne_p)
      (by intro i u hw; fin_cases i
          · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hr2_ne_p u hw
          · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hr2_ne_q1 u hw
          · exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 hr2_ne_q2 u hw)
      (by intro i j hij u
          refine fin3_lt_cases (P := fun a b ↦ φ (lowerInitSub (k3 a) u) ≠ v3 b) ?_ ?_ ?_ i j hij
          · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hr2_ne_q1) hr2_ne_p.symm hpq1 u
          · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hr2_ne_q2) hr2_ne_p.symm hpq2 u
          · exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (hrk := hr2_ne_q2) hr2_ne_q1.symm hq u)
      a₀ ha₀_low (fun i ↦ ?_)
    refine exists_nc_of_wronskian_at_slot h.multiAffine φ (k3 i) (v3 i)
      ⟨lagW3 (dIdx (k3 i) r₂), lagW3_ne_top4V _⟩ ?_ a₀ (ha₀_W i)
    intro u; fin_cases i
    · exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hr2_ne_p u
    · exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hr2_ne_q1 u
    · exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 hr2_ne_q2 u
  let G_r2 : MvPolynomial (InitialVertex 4) K :=
    if clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 then clearedCollapseUpper P φ r₂ (topASub P)
    else clearedCollapseUpper P φ r₂ (topBSub P)
  have hGr2_ne : G_r2 ≠ 0 := by
    dsimp only [G_r2]; split_ifs with h1
    · exact h1
    · exact hAB_r2_ne.resolve_left h1
  let Gopen : MvPolynomial (InitialVertex 4) K :=
    G_r2 * rename (φ ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩)
  have hGopen_ne : Gopen ≠ 0 := by
    refine mul_ne_zero hGr2_ne ?_
    intro h0
    rw [show (φ ∘ lowerInitSub r₂) = (lowerInitSub r₂ ∘ pairCollapse4 v₁ v₂) from funext hφ_low_r2,
      ← rename_rename] at h0
    exact hW_v (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
  -- Diagonal 4-var sweep on `upper r₁` via `edgeY5 r₁ (r₁.succAbove i)`!
  let v4 : Fin 4 → InitialVertex 4 := fun i ↦ edgeY5 r₁ (r₁.succAbove i) (Fin.succAbove_ne r₁ i).symm
  let ProdW : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
    (∏ i : Fin 4, rename (φ ∘ lowerInitSub (r₁.succAbove i))
      (wronskianSub P ⟨lagW3 (dIdx (r₁.succAbove i) r₁), lagW3_ne_top4V _⟩))
  have hProdW_ne : ProdW ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hGopen_ne (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow_A_ne m))
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
    set m := r₁.succAbove i
    have hm1 : m ≠ r₁ := Fin.succAbove_ne r₁ i
    by_cases hm2 : m = r₂
    · intro h0; rw [hm2] at h0
      rw [show (φ ∘ lowerInitSub r₂) = (lowerInitSub r₂ ∘ pairCollapse4 v₁ v₂) from funext hφ_low_r2,
        ← rename_rename] at h0
      exact hW_v (rename_injective _ (lowerInitSub_injective r₂) (by rw [h0, map_zero]))
    · have hmem : m = p ∨ m = q₁ ∨ m = q₂ := fin5_mem_of_card5_ne2 hdisj hm1 hm2
      intro h0
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (rename_injective _ (pairCollapse5_w2_lower_inj hpq1 hpq2 hq hdisj hmem) (by rw [h0, map_zero]))
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hProdW_ne
  dsimp only [ProdW] at ha₀; rw [map_mul, map_mul, map_prod, map_prod] at ha₀
  have ha₀_G : eval a₀ Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).1
  have ha₀_low (m : Fin 5) : eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
    have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).1).2) m (Finset.mem_univ m)
    rwa [eval_rename] at hm
  have ha₀_W (i : Fin 4) : eval (a₀ ∘ φ ∘ lowerInitSub (r₁.succAbove i))
      (wronskianSub P ⟨lagW3 (dIdx (r₁.succAbove i) r₁), lagW3_ne_top4V _⟩) ≠ 0 := by
    have hi := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha₀).2) i (Finset.mem_univ i)
    rwa [eval_rename] at hi
  have hZ1_indep (a0 : InitialData 4 K) (val : K) :
      eval (update a0 (edgeY5 r₁ r₂ hr) val ∘ φ) (lowerB4 (polyFn P) r₁) *
        eval (a0 ∘ φ) (lowerA4 (polyFn P) r₁) =
      eval (a0 ∘ φ) (lowerB4 (polyFn P) r₁) *
        eval (update a0 (edgeY5 r₁ r₂ hr) val ∘ φ) (lowerA4 (polyFn P) r₁) := by
    have hslot : lowerInitSub r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ = edgeY5 r₁ r₂ hr :=
      lowerInitSub_lagW3_dIdx r₁ r₂ hr
    have hupd : ((update a0 (edgeY5 r₁ r₂ hr) val ∘ φ) ∘ lowerInitSub r₁) =
        update (a0 ∘ lowerInitSub r₁) ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ val ∘ pairCollapse4 u₁ u₂ := by
      funext u; dsimp only [Function.comp_apply]; rw [hφ_low_r1 u]
      by_cases hu : pairCollapse4 u₁ u₂ u = ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩
      · rw [hu, hslot, update_self, update_self]
      · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu (lowerInitSub_injective r₁ (heq.trans hslot.symm)))]; rfl
    have hbase : ((a0 ∘ φ) ∘ lowerInitSub r₁) = (a0 ∘ lowerInitSub r₁) ∘ pairCollapse4 u₁ u₂ :=
      funext fun u ↦ by dsimp only [Function.comp_apply]; rw [hφ_low_r1 u]
    rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
      eval_rename, eval_rename, eval_rename, eval_rename, hupd, hbase]
    exact pair_indep_of_wronskianZeroOnPair h.multiAffine
      (by intro heq; have h1 := congrArg (lowerInitSub r₁) heq; rw [hu1] at h1
          have : Cube.weight (lowerInitSub r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩).1 = 3 := by
            rw [lowerInitSub_weight]; exact weight_lagW3 _
          have h2 : Cube.weight (w2Init p q₁ hpq1).1 = 2 := w2Init_weight_eq p q₁ hpq1
          rw [h1, h2] at this; omega)
      (by intro heq; have h1 := congrArg (lowerInitSub r₁) heq; rw [hu2] at h1
          have : Cube.weight (lowerInitSub r₁ ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩).1 = 3 := by
            rw [lowerInitSub_weight]; exact weight_lagW3 _
          have h2 : Cube.weight (w2Init p q₂ hpq2).1 = 2 := w2Init_weight_eq p q₂ hpq2
          rw [h1, h2] at this; omega)
      hW_u (a0 ∘ lowerInitSub r₁) val
  have hW_r10 : wronskianSub P ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩ = 0 := by
    refine eval_zero_of_triangular_sweep h.multiAffine φ r₁ (Equiv.refl (Fin 4)) v4
      (pairCollapse5_w2_upper_inj hpq1 hpq2 hq hdisj hr1_ne_p)
      (by intro i j heq
          dsimp only [v4] at heq
          have hbit : (edgeY5 r₁ (r₁.succAbove i) (Fin.succAbove_ne r₁ i).symm).1 (r₁.succAbove j) = false := by
            rw [heq]; simp [edgeY5_val]
          simp [edgeY5_val] at hbit; exact hbit.symm)
      (by intro i u hw; exact pairCollapse5_w2_upper_ne_edgeY5 hpq1 hpq2 _ u hw)
      (by intro i j hij u
          exact pairCollapse5_w2_lower_ne_edgeY5 hpq1 hpq2 (Fin.succAbove_ne r₁ i)
            (fun h ↦ (ne_of_lt hij) (Fin.succAbove_right_injective h)) u)
      Gopen a₀ ha₀_G ha₀_low (fun i ↦ ?_) (wronskianSub P ⟨lagW3 (dIdx r₁ r₂), lagW3_ne_top4V _⟩) ?_
    · refine exists_nc_of_wronskian_at_slot h.multiAffine φ (r₁.succAbove i) (v4 i)
        ⟨lagW3 (dIdx (r₁.succAbove i) r₁), lagW3_ne_top4V _⟩ ?_ a₀ (ha₀_W i)
      intro u; exact pairCollapse5_w2_lower_eq_edgeY5_iff hpq1 hpq2 _ u
    · intro a0 ha0_G ha0_low
      dsimp only [Gopen] at ha0_G; rw [map_mul, eval_rename] at ha0_G
      have hGr2_a : eval a0 G_r2 ≠ 0 := (mul_ne_zero_iff.mp ha0_G).1
      have hWr2_a : eval (a0 ∘ φ ∘ lowerInitSub r₂) (wronskianSub P ⟨lagW3 (dIdx r₂ r₁), lagW3_ne_top4V _⟩) ≠ 0 :=
        (mul_ne_zero_iff.mp ha0_G).2
      have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
        degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
      have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
        degreeOf_restrictNonTop_le h.multiAffine u
      have hABr2_a : eval (collapseUpperProf P φ a0 r₂) (topASub P) ≠ 0 ∨
          eval (collapseUpperProf P φ a0 r₂) (topBSub P) ≠ 0 := by
        dsimp only [G_r2] at hGr2_a; split_ifs at hGr2_a with h1
        · rw [eval_clearedCollapseUpper φ r₂ _ hAdeg a0 ha0_low] at hGr2_a; exact Or.inl (right_ne_zero_of_mul hGr2_a)
        · rw [eval_clearedCollapseUpper φ r₂ _ hBdeg a0 ha0_low] at hGr2_a; exact Or.inr (right_ne_zero_of_mul hGr2_a)
      exact wronskian_zero_at_collapseUpper_of_edgeY5 h φ hr
        (pairCollapse5_w2_eq_edgeY5_iff hpq1 hpq2 hr) hZ1_indep a0 ha0_low hWr2_a hABr2_a
  exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _ hW_r10

/-- Helper: if `F` has `degreeOf v = 0` for all `v ∉ S`, then `eval f F = eval g F` whenever `f`
and `g` agree on `S`. -/
theorem eval_eq_of_eq_on_vars_b3 {σ : Type*} [DecidableEq σ]
    (F : MvPolynomial σ K) (f g : σ → K) (heq : ∀ v ∈ F.vars, f v = g v) :
    eval f F = eval g F :=
  eval_congr_vars heq

theorem eval_eq_of_eq_on_finset {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {S : Finset σ} (hdeg : ∀ v : σ, v ∉ S → F.degreeOf v = 0)
    {f g : σ → K} (hfg : ∀ v ∈ S, f v = g v) :
    eval f F = eval g F := by
  refine eval_eq_of_eq_on_vars_b3 F f g fun v hv ↦ ?_
  by_contra hne
  have hvS : v ∉ S := fun hvS ↦ hne (hfg v hvS)
  have hne0 : F.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
  exact hne0 (hdeg v hvS)

def w1I34 (m : Fin 5) : InitialVertex 4 := ⟨fun k ↦ decide (k = m), by revert m; decide⟩

def φ34 : InitialVertex 4 → InitialVertex 4 :=
  pairCollapse5 (edgeY5 3 2 (by decide)) (edgeY5 3 4 (by decide)) ∘ pairCollapse5 (w1I34 0) (w1I34 1)

def φLow3 : NonTop4 → NonTop4 :=
  pairCollapse4 ⟨lagW3 2, lagW3_ne_top4V 2⟩ ⟨lagW3 3, lagW3_ne_top4V 3⟩ ∘ pairCollapse4 (w1Sub 0) (w1Sub 1)

def emb34_4 (u : NonTop4) : InitialVertex 4 :=
  if u = ⟨lagW3 3, lagW3_ne_top4V 3⟩ then edgeY5 3 2 (by decide) else lowerInitSub 4 u

theorem emb34_4_inj : Function.Injective emb34_4 := by
  intro u v h; revert u v h; decide

theorem φ34_low3 (u : NonTop4) : φ34 (lowerInitSub 3 u) = lowerInitSub 3 (φLow3 u) := by
  revert u; decide

theorem φ34_low2 (u : NonTop4) : φ34 (lowerInitSub 2 u) = lowerInitSub 2 (pairCollapse4 (w1Sub 0) (w1Sub 1) u) := by
  revert u; decide

theorem φ34_low4 (u : NonTop4) : φ34 (lowerInitSub 4 u) = emb34_4 (pairCollapse4 (w1Sub 0) (w1Sub 1) u) := by
  revert u; decide

theorem φ34_low0_inj : Function.Injective (φ34 ∘ lowerInitSub 0) := by
  intro u v h; revert u v h; decide

theorem φ34_low1_inj : Function.Injective (φ34 ∘ lowerInitSub 1) := by
  intro u v h; revert u v h; decide
end Block3Nonvanish

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
