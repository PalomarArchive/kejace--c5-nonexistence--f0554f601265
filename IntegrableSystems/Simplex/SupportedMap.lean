module

public import Mathlib.Logic.Function.Basic

/-!
# Maps supported on three coordinates

`onTriple R i j k` applies `R` to the indicated ordered coordinates of a configuration,
leaving every other coordinate unchanged. When the indices are distinct, `onTriple_read`
identifies the three output coordinates with the output of `R`.
-/

@[expose] public section

namespace IntegrableSystems.Simplex

/-- An ordered triple, with right-associated products. -/
abbrev Triple (X : Type*) := X × X × X

variable {ι X : Type*} [DecidableEq ι]

/-- Read the three indicated coordinates in the given order. -/
def readTriple (x : ι → X) (i j k : ι) : Triple X := (x i, x j, x k)

/-- Replace only coordinates `i`, `j`, `k` with the output of the triple map. -/
def onTriple (R : Triple X → Triple X) (i j k : ι) (x : ι → X) : ι → X :=
  let y := R (readTriple x i j k)
  Function.update (Function.update (Function.update x i y.1) j y.2.1) k y.2.2

/-- Coordinates outside the support do not change. -/
theorem onTriple_of_ne (R : Triple X → Triple X) (i j k l : ι) (x : ι → X)
    (hli : l ≠ i) (hlj : l ≠ j) (hlk : l ≠ k) : onTriple R i j k x l = x l := by
  simp [onTriple, hli, hlj, hlk]

/-- On three distinct coordinates, the supported map has exactly the declared triple output. -/
theorem onTriple_read (R : Triple X → Triple X) (i j k : ι) (x : ι → X)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    readTriple (onTriple R i j k x) i j k = R (readTriple x i j k) := by
  simp [readTriple, onTriple, hij, hik, hjk]

/-- Applying two maps on the same distinct coordinates agrees with supporting their composition. -/
theorem onTriple_comp (R S : Triple X → Triple X) (i j k : ι) (x : ι → X)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    onTriple (R ∘ S) i j k x = onTriple R i j k (onTriple S i j k x) := by
  funext l
  by_cases hli : l = i <;> by_cases hlj : l = j <;> by_cases hlk : l = k
  all_goals simp_all [onTriple, readTriple, Function.comp_apply]

end IntegrableSystems.Simplex
