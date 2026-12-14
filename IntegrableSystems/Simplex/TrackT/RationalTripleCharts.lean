module

public import IntegrableSystems.Simplex.TrackT.RationalExpression

/-!
# Polynomial numerator/denominator maps and their exact formal path charts

Polynomial substitution into finite rational syntax gives the actual four-step paths.
The polynomial chart retains every denominator at every local call, including those
that disappear from simplified endpoint fractions.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.Simplex.TrackT.RationalTripleCharts

open MvPolynomial RefactorizationPrinciple RationalExpression

variable {K σ ρ A : Type*} [CommRing K] [CommRing A]

/-- Polynomial syntax used only to substitute rational expressions without quotienting them. -/
inductive PolynomialTerm (σ K : Type*) [CommRing K] where
  | C : K → PolynomialTerm σ K
  | X : σ → PolynomialTerm σ K
  | add : PolynomialTerm σ K → PolynomialTerm σ K → PolynomialTerm σ K
  | mul : PolynomialTerm σ K → PolynomialTerm σ K → PolynomialTerm σ K

namespace PolynomialTerm

/-- The polynomial represented by a finite term. -/
def polynomial : PolynomialTerm σ K → MvPolynomial σ K
  | .C a => MvPolynomial.C a
  | .X i => MvPolynomial.X i
  | .add p q => polynomial p + polynomial q
  | .mul p q => polynomial p * polynomial q

/-- Every polynomial has finite syntax, with no restriction on its coefficients or support. -/
theorem exists_term (p : MvPolynomial σ K) : ∃ t : PolynomialTerm σ K, polynomial t = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.C a, rfl⟩
  | add p q hp hq =>
      obtain ⟨p', rfl⟩ := hp
      obtain ⟨q', rfl⟩ := hq
      exact ⟨.add p' q', rfl⟩
  | mul_X p i hp =>
      obtain ⟨p', rfl⟩ := hp
      exact ⟨.mul p' (.X i), rfl⟩

/-- A finite presentation of an arbitrary polynomial. -/
def ofPolynomial (p : MvPolynomial σ K) : PolynomialTerm σ K := (exists_term p).choose

theorem polynomial_ofPolynomial (p : MvPolynomial σ K) : polynomial (ofPolynomial p) = p :=
  (exists_term p).choose_spec

/-- Substitution retains the full syntax of all rational inputs. -/
def subst (x : σ → Expr ρ K) : PolynomialTerm σ K → Expr ρ K
  | .C a => .poly (MvPolynomial.C a)
  | .X i => x i
  | .add p q => .add (subst x p) (subst x q)
  | .mul p q => .mul (subst x p) (subst x q)

theorem eval_subst (φ : K →+* A) (y : ρ → A) (x : σ → Expr ρ K)
    (p : PolynomialTerm σ K) :
    Expr.eval φ y (subst x p) = eval₂ φ (fun i ↦ Expr.eval φ y (x i)) (polynomial p) := by
  induction p <;> simp_all [subst, polynomial, Expr.eval]

theorem regular_subst (φ : K →+* A) (y : ρ → A) (x : σ → Expr ρ K)
    (hx : ∀ i, Expr.Regular φ y (x i)) (p : PolynomialTerm σ K) :
    Expr.Regular φ y (subst x p) := by
  induction p <;> simp_all [subst, Expr.Regular]

end PolynomialTerm

/-- Rational-expression substitution for arbitrary polynomial data. -/
def polynomialSubst (p : MvPolynomial σ K) (x : σ → Expr ρ K) : Expr ρ K :=
  PolynomialTerm.subst x (PolynomialTerm.ofPolynomial p)

theorem eval_polynomialSubst (φ : K →+* A) (y : ρ → A) (p : MvPolynomial σ K)
    (x : σ → Expr ρ K) :
    Expr.eval φ y (polynomialSubst p x) = eval₂ φ (fun i ↦ Expr.eval φ y (x i)) p := by
  rw [polynomialSubst, PolynomialTerm.eval_subst, PolynomialTerm.polynomial_ofPolynomial]

theorem regular_polynomialSubst (φ : K →+* A) (y : ρ → A) (p : MvPolynomial σ K)
    (x : σ → Expr ρ K) (hx : ∀ i, Expr.Regular φ y (x i)) :
    Expr.Regular φ y (polynomialSubst p x) :=
  PolynomialTerm.regular_subst φ y x hx _

/-- A local triple in the standard three-coordinate evaluation order. -/
def tripleVector {X : Type*} (t : Triple X) : Fin 3 → X := ![t.1, t.2.1, t.2.2]

/-- The numerator/denominator formula in a commutative target ring. Its useful domain is
the unit chart; no total rational identity at nonunit denominators is asserted. -/
def ringMap (φ : K →+* A) (P Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple A) : Triple A :=
  let v := fun i ↦ eval₂ φ (tripleVector t) (P i) * Ring.inverse (eval₂ φ (tripleVector t) (Q i))
  (v 0, v 1, v 2)

/-- The three original local denominator conditions. -/
def UnitChart (φ : K →+* A) (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple A) : Prop :=
  ∀ i, IsUnit (eval₂ φ (tripleVector t) (Q i))

/-- The same triple update, retaining the syntax of each denominator. -/
def expressionMap (P Q : Fin 3 → MvPolynomial (Fin 3) K)
    (t : Triple (Expr σ K)) : Triple (Expr σ K) :=
  let v := fun i ↦ Expr.mul (polynomialSubst (P i) (tripleVector t))
    (.inv (polynomialSubst (Q i) (tripleVector t)))
  (v 0, v 1, v 2)

/-- Evaluation of a triple of formal expressions. -/
def evalTriple (φ : K →+* A) (x : σ → A) (t : Triple (Expr σ K)) : Triple A :=
  (Expr.eval φ x t.1, Expr.eval φ x t.2.1, Expr.eval φ x t.2.2)

/-- Evaluation of the six formal coordinate expressions. -/
def evalState (φ : K →+* A) (x : σ → A) (s : State (Expr σ K)) : State A := Expr.eval φ x ∘ s

/-- Evaluating formal substitution gives the literal polynomial numerator/denominator map. -/
theorem eval_expressionMap (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple (Expr σ K)) :
    evalTriple φ x (expressionMap P Q t) = ringMap φ P Q (evalTriple φ x t) := by
  have hv : (fun i ↦ Expr.eval φ x (tripleVector t i)) = tripleVector (evalTriple φ x t) := by
    funext i
    fin_cases i <;> rfl
  simp only [expressionMap, evalTriple, Expr.eval, eval_polynomialSubst, hv]
  rfl

private theorem evalTriple_readTriple (φ : K →+* A) (x : σ → A)
    (s : State (Expr σ K)) (i j k : Fin 6) :
    evalTriple φ x (readTriple s i j k) = readTriple (evalState φ x s) i j k := rfl

/-- Every supported formal update evaluates to the actual numerator/denominator update. -/
theorem evalState_onTriple (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K)) (i j k : Fin 6) :
    evalState φ x (onTriple (expressionMap P Q) i j k s) =
      onTriple (ringMap φ P Q) i j k (evalState φ x s) := by
  have h := eval_expressionMap φ x P Q (readTriple s i j k)
  rw [evalTriple_readTriple] at h
  have h0 := congrArg Prod.fst h
  have h1 := congrArg (fun t ↦ t.2.1) h
  have h2 := congrArg (fun t ↦ t.2.2) h
  simp only [evalTriple] at h0 h1 h2
  simp only [evalState, onTriple, Function.comp_update, h0, h1, h2]

/-- Evaluation follows both formal paths in their original support order. -/
theorem paths_eval (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K)) :
    evalState φ x (leftPath (expressionMap P Q) s) =
        leftPath (ringMap φ P Q) (evalState φ x s) ∧
      evalState φ x (rightPath (expressionMap P Q) s) =
        rightPath (ringMap φ P Q) (evalState φ x s) := by
  constructor <;> simp only [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    evalState_onTriple]

/-- The formal input to each of the eight calls evaluates to the actual intermediate input. -/
theorem inputs_eval (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K)) (i : Fin 4) :
    evalTriple φ x (leftInputs (expressionMap P Q) s i) =
        leftInputs (ringMap φ P Q) (evalState φ x s) i ∧
      evalTriple φ x (rightInputs (expressionMap P Q) s i) =
        rightInputs (ringMap φ P Q) (evalState φ x s) i := by
  fin_cases i <;> simp [leftInputs, rightInputs, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄,
    evalTriple_readTriple, evalState_onTriple]

/-- Regularity of all six coordinate expressions. -/
def StateRegular (φ : K →+* A) (x : σ → A) (s : State (Expr σ K)) : Prop :=
  ∀ i, Expr.Regular φ x (s i)

/-- A call guard retains the full expression inside each denominator inverse. -/
def CallRegular (φ : K →+* A) (x : σ → A)
    (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple (Expr σ K)) : Prop :=
  ∀ i, Expr.Regular φ x (.inv (polynomialSubst (Q i) (tripleVector t)))

/-- An actual call on regular inputs makes every original denominator expression regular. -/
theorem callRegular_of_unitChart (φ : K →+* A) (x : σ → A)
    (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple (Expr σ K))
    (ht : ∀ i, Expr.Regular φ x (tripleVector t i))
    (hq : UnitChart φ Q (evalTriple φ x t)) : CallRegular φ x Q t := by
  intro i
  refine ⟨regular_polynomialSubst φ x (Q i) _ ht, ?_⟩
  rw [eval_polynomialSubst]
  convert hq i using 1
  congr 2
  funext j
  fin_cases j <;> rfl

/-- Forgetting syntax regularity recovers precisely the actual local denominator units. -/
theorem unitChart_of_callRegular (φ : K →+* A) (x : σ → A)
    (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple (Expr σ K))
    (hq : CallRegular φ x Q t) : UnitChart φ Q (evalTriple φ x t) := by
  intro i
  have hi := (hq i).2
  rw [eval_polynomialSubst] at hi
  convert hi using 1
  congr 2
  funext j
  fin_cases j <;> rfl

private theorem regular_read {φ : K →+* A} {x : σ → A} {s : State (Expr σ K)}
    (hs : StateRegular φ x s) (i j k : Fin 6) :
    ∀ l, Expr.Regular φ x (tripleVector (readTriple s i j k) l) := by
  intro l
  fin_cases l <;> exact hs _

private theorem regular_update {φ : K →+* A} {x : σ → A} {s : State (Expr σ K)}
    {i : Fin 6} {v : Expr σ K} (hs : StateRegular φ x s) (hv : Expr.Regular φ x v) :
    StateRegular φ x (Function.update s i v) := by
  intro l
  by_cases hl : l = i
  · subst l
    simpa using hv
  · simpa [Function.update_of_ne hl] using hs l

/-- One actual supported call propagates regularity of every formal state coordinate. -/
theorem onTriple_regular (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K)) (i j k : Fin 6)
    (hs : StateRegular φ x s)
    (hq : UnitChart φ Q (evalTriple φ x (readTriple s i j k))) :
    StateRegular φ x (onTriple (expressionMap P Q) i j k s) := by
  have ht := regular_read hs i j k
  have hc := callRegular_of_unitChart φ x Q _ ht hq
  have ho (l : Fin 3) : Expr.Regular φ x
      (.mul (polynomialSubst (P l) (tripleVector (readTriple s i j k)))
        (.inv (polynomialSubst (Q l) (tripleVector (readTriple s i j k))))) :=
    ⟨regular_polynomialSubst φ x (P l) _ ht, hc l⟩
  exact regular_update (regular_update (regular_update hs (ho 0)) (ho 1)) (ho 2)

/-- The original eight local unit charts make all formal calls and both complete formal
paths regular. Every intermediate call is used in its actual order. -/
theorem formal_paths_regular (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K))
    (hs : StateRegular φ x s)
    (hc : PathsDomain (ringMap φ P Q) (UnitChart φ Q) (evalState φ x s)) :
    PathsDomain (expressionMap P Q) (CallRegular φ x Q) s ∧
      StateRegular φ x (leftPath (expressionMap P Q) s) ∧
      StateRegular φ x (rightPath (expressionMap P Q) s) := by
  have hd (i : Fin 4) :
      UnitChart φ Q (evalTriple φ x (leftInputs (expressionMap P Q) s i)) ∧
      UnitChart φ Q (evalTriple φ x (rightInputs (expressionMap P Q) s i)) := by
    rw [(inputs_eval φ x P Q s i).1, (inputs_eval φ x P Q s i).2]
    exact hc i
  have hl1 := onTriple_regular φ x P Q s 0 1 2 hs (hd 0).1
  have hl2 := onTriple_regular φ x P Q _ 0 3 4 hl1 (hd 1).1
  have hl3 := onTriple_regular φ x P Q _ 1 3 5 hl2 (hd 2).1
  have hl4 := onTriple_regular φ x P Q _ 2 4 5 hl3 (hd 3).1
  have hr1 := onTriple_regular φ x P Q s 2 4 5 hs (hd 0).2
  have hr2 := onTriple_regular φ x P Q _ 1 3 5 hr1 (hd 1).2
  have hr3 := onTriple_regular φ x P Q _ 0 3 4 hr2 (hd 2).2
  have hr4 := onTriple_regular φ x P Q _ 0 1 2 hr3 (hd 3).2
  refine ⟨?_, hl4, hr4⟩
  intro i
  fin_cases i
  · exact ⟨callRegular_of_unitChart φ x Q _ (regular_read hs 0 1 2) (hd 0).1,
      callRegular_of_unitChart φ x Q _ (regular_read hs 2 4 5) (hd 0).2⟩
  · exact ⟨callRegular_of_unitChart φ x Q _ (regular_read hl1 0 3 4) (hd 1).1,
      callRegular_of_unitChart φ x Q _ (regular_read hr1 1 3 5) (hd 1).2⟩
  · exact ⟨callRegular_of_unitChart φ x Q _ (regular_read hl2 1 3 5) (hd 2).1,
      callRegular_of_unitChart φ x Q _ (regular_read hr2 0 3 4) (hd 2).2⟩
  · exact ⟨callRegular_of_unitChart φ x Q _ (regular_read hl3 2 4 5) (hd 3).1,
      callRegular_of_unitChart φ x Q _ (regular_read hr3 0 1 2) (hd 3).2⟩

/-- The polynomial guard for all three denominators in one actual formal call. -/
def callGuard (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple (Expr σ K)) :
    MvPolynomial σ K :=
  ∏ i, Expr.guard (.inv (polynomialSubst (Q i) (tripleVector t)))

/-- The product of all twenty-four denominator-expression guards in the two four-step paths. -/
def pathGuard (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K)) :
    MvPolynomial σ K :=
  ∏ i : Fin 4, callGuard Q (leftInputs (expressionMap P Q) s i) *
    callGuard Q (rightInputs (expressionMap P Q) s i)

private theorem callGuard_iff (φ : K →+* A) (x : σ → A)
    (Q : Fin 3 → MvPolynomial (Fin 3) K) (t : Triple (Expr σ K)) :
    IsUnit (eval₂ φ x (callGuard Q t)) ↔ CallRegular φ x Q t := by
  simp [callGuard, CallRegular, ← Expr.regular_iff_guard_isUnit]

/-- The polynomial guard is exactly the original eight-call domain on regular formal
inputs. Denominators canceled from endpoint fractions are still present in this equivalence. -/
theorem isUnit_pathGuard_iff (φ : K →+* A) (x : σ → A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) (s : State (Expr σ K))
    (hs : StateRegular φ x s) :
    IsUnit (eval₂ φ x (pathGuard P Q s)) ↔
      PathsDomain (ringMap φ P Q) (UnitChart φ Q) (evalState φ x s) := by
  have hg : IsUnit (eval₂ φ x (pathGuard P Q s)) ↔
      PathsDomain (expressionMap P Q) (CallRegular φ x Q) s := by
    simp [pathGuard, PathsDomain, callGuard_iff]
  rw [hg]
  constructor
  · intro h i
    have hl := unitChart_of_callRegular φ x Q _ (h i).1
    have hr := unitChart_of_callRegular φ x Q _ (h i).2
    rw [(inputs_eval φ x P Q s i).1] at hl
    rw [(inputs_eval φ x P Q s i).2] at hr
    exact ⟨hl, hr⟩
  · intro h
    exact (formal_paths_regular φ x P Q s hs h).1

/-- Universal six-coordinate initial state. -/
def variableState : State (Expr (Fin 6) K) := fun i ↦ .poly (MvPolynomial.X i)

theorem variableState_regular (φ : K →+* A) (x : State A) : StateRegular φ x variableState :=
  fun _ ↦ trivial

theorem evalState_variableState (φ : K →+* A) (x : State A) : evalState φ x variableState = x := by
  funext i
  simp [evalState, variableState, Expr.eval]

/-- The exact polynomial chart for the two actual four-step rational paths. -/
def chartPolynomial (P Q : Fin 3 → MvPolynomial (Fin 3) K) : MvPolynomial (Fin 6) K :=
  pathGuard P Q variableState

/-- The chart polynomial describes exactly all eight actual local denominator charts in
any commutative target ring. No endpoint denominator simplification changes this domain. -/
theorem chartPolynomial_isUnit_iff (φ : K →+* A) (x : State A)
    (P Q : Fin 3 → MvPolynomial (Fin 3) K) :
    IsUnit (eval₂ φ x (chartPolynomial P Q)) ↔
      PathsDomain (ringMap φ P Q) (UnitChart φ Q) x := by
  simpa only [chartPolynomial, evalState_variableState] using
    isUnit_pathGuard_iff φ x P Q variableState (variableState_regular φ x)

section Field

variable {F : Type*} [Field F]

/-- Over a field, the exact eight-call chart is the nonvanishing of one polynomial. -/
theorem chartPolynomial_ne_zero_iff (x : State F)
    (P Q : Fin 3 → MvPolynomial (Fin 3) F) :
    MvPolynomial.eval x (chartPolynomial P Q) ≠ 0 ↔
      PathsDomain (ringMap (RingHom.id F) P Q) (UnitChart (RingHom.id F) Q) x := by
  simpa only [isUnit_iff_ne_zero, eval₂_id] using chartPolynomial_isUnit_iff (RingHom.id F) x P Q

/-- A scalar tetrahedron identity on a nonempty exact rational path chart extends to every
commutative target ring on its actual unit chart. The proof derives the formal cleared
identities from the scalar hypothesis over the infinite field. -/
theorem tetrahedron_transfer [Infinite F] (P Q : Fin 3 → MvPolynomial (Fin 3) F)
    (hne : ∃ y : State F,
      PathsDomain (ringMap (RingHom.id F) P Q) (UnitChart (RingHom.id F) Q) y)
    (hTE : ∀ y : State F,
      PathsDomain (ringMap (RingHom.id F) P Q) (UnitChart (RingHom.id F) Q) y →
        leftPath (ringMap (RingHom.id F) P Q) y = rightPath (ringMap (RingHom.id F) P Q) y)
    (φ : F →+* A) (x : State A) (hx : PathsDomain (ringMap φ P Q) (UnitChart φ Q) x) :
    leftPath (ringMap φ P Q) x = rightPath (ringMap φ P Q) x := by
  have hD : chartPolynomial P Q ≠ 0 := by
    obtain ⟨y, hy⟩ := hne
    have hd := (chartPolynomial_ne_zero_iff y P Q).mpr hy
    intro he
    exact hd (by rw [he, map_zero])
  have hreg := (formal_paths_regular φ x P Q variableState (variableState_regular φ x)
    (by simpa only [evalState_variableState] using hx)).2
  have hp := paths_eval φ x P Q variableState
  simp only [evalState_variableState] at hp
  rw [← hp.1, ← hp.2]
  funext i
  apply eval_eq_of_scalar_identity (chartPolynomial P Q) hD
    (leftPath (expressionMap P Q) variableState i) (rightPath (expressionMap P Q) variableState i)
    ?_ ?_ φ x (hreg.1 i) (hreg.2 i)
  · intro y hy
    have hd := (chartPolynomial_ne_zero_iff y P Q).mp hy
    have hr := (formal_paths_regular (RingHom.id F) y P Q variableState
      (variableState_regular (RingHom.id F) y)
      (by simpa only [evalState_variableState] using hd)).2
    exact ⟨hr.1 i, hr.2 i⟩
  · intro y hy
    have hd := (chartPolynomial_ne_zero_iff y P Q).mp hy
    have hs := paths_eval (RingHom.id F) y P Q variableState
    simp only [evalState_variableState] at hs
    exact (congrFun hs.1 i).trans ((congrFun (hTE y hd) i).trans (congrFun hs.2 i).symm)

end Field

end IntegrableSystems.Simplex.TrackT.RationalTripleCharts
