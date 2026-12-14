module

public import IntegrableSystems.BHCC.PolynomialJetTower
public import IntegrableSystems.Cube.CountingCompletion

/-!
# Explicit nonconstant backgrounds from Hamming-weight layers

Prescribe four values on initial weights zero through three. Every lower face
then has the same local data, and every upper face has the same local data
after the first solve. Two actual slope guards therefore construct a complete
regular background for any multiaffine rule. This does not prove that either
guard is achievable for an arbitrary rule, or that agreement on this special
four-parameter set implies five-cube consistency.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.LayeredBackground

open Cube Cube.CountingCompletion

variable {K : Type*} [Field K]

/-- Initial values depend only on Hamming weight; only u(0),...,u(3) are read. -/
def initial (u : ℕ → K) : InitialData 4 K := fun v ↦ u (weight v.val)

/-- The common lower face, with the standard zero placeholder at its top. -/
def lowerProfile (u : ℕ → K) (v : Vertex 4) : K :=
  if weight v < 4 then u (weight v) else 0

/-- The common upper face after solving the lower faces. -/
def upperProfile (Q : (Vertex 4 → K) → K) (u : ℕ → K) (v : Vertex 4) : K :=
  if 1 + weight v < 4 then u (1 + weight v)
  else if 1 + weight v = 4 then solve4 Q (lowerProfile u) else 0

theorem lower4_initial (u : ℕ → K) (j : Fin 5) :
    lower4 (initial u) j = lowerProfile u := by
  funext v
  simp [lower4, ext0, initial, lowerProfile, weight_insertNth]

theorem upper4_initial (Q : (Vertex 4 → K) → K) (u : ℕ → K) (i : Fin 5) :
    upper4 Q (initial u) i = upperProfile Q u := by
  funext v
  simp [upper4, ext1, initial, upperProfile, weight_insertNth,
    lowerVal4, lower4_initial]

/-- Agreement on the layered locus is automatic, even for inconsistent rules. -/
theorem agree4_initial (Q : (Vertex 4 → K) → K) (u : ℕ → K) :
    Agree4 Q (initial u) := by
  intro i
  simp [top4, upper4_initial]

/-- The actual ten forward guards reduce to two slopes, without replacing either. -/
theorem forwardRegular4_initial_iff (Q : (Vertex 4 → K) → K) (u : ℕ → K) :
    ForwardRegular4 Q (initial u) ↔
      slope4 Q (lowerProfile u) ≠ 0 ∧ slope4 Q (upperProfile Q u) ≠ 0 := by
  simp [ForwardRegular4, lower4_initial, upper4_initial]

/-- The two guarded solves give an explicit background satisfying all ten faces. -/
theorem completion {Q : (Vertex 4 → K) → K} (hQ : MultiAffine4 Q) (u : ℕ → K)
    (hl : slope4 Q (lowerProfile u) ≠ 0)
    (hu : slope4 Q (upperProfile Q u) ≠ 0) :
    (∀ v : InitialVertex 4, fill4 Q (initial u) v.val = u (weight v.val)) ∧
      ∀ (i : Fin 5) (b : Bool), Q (fun v ↦ fill4 Q (initial u) (Fin.insertNth i b v)) = 0 := by
  exact satisfiesFaces_of_agree4 hQ
    ((forwardRegular4_initial_iff Q u).mpr ⟨hl, hu⟩) (agree4_initial Q u) (fun _ ↦ ())

/-- A consistent polynomial rule has arbitrary formal jets around each such
regular layered background. No regular constant root is required. -/
theorem exists_jet_tower [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P)) (u : ℕ → K)
    (hl : slope4 (polyFn P) (lowerProfile u) ≠ 0)
    (hu : slope4 (polyFn P) (upperProfile (polyFn P) u) ≠ 0)
    (a : InitialData 4 (PowerSeries K))
    (ha : ∀ v, PowerSeries.constantCoeff (a v) = u (weight v.val)) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = fill4 (polyFn P) (initial u) v) ∧
      ∀ N, 0 < N → ∀ (i : Fin 5) (b : Bool),
        faceJetForcing P N x i b +
          ∑ v, MvPolynomial.eval
            (fun w ↦ fill4 (polyFn P) (initial u) (Fin.insertNth i b w))
            (MvPolynomial.pderiv v P) *
              PowerSeries.coeff N (x (Fin.insertNth i b v)) = 0 := by
  have hr := (forwardRegular4_initial_iff (polyFn P) u).mpr ⟨hl, hu⟩
  have hcomplete := completion (multiAffine4_polyFn hP) u hl hu
  apply BHCC.exists_jet_tower_at hP hc (fill4 (polyFn P) (initial u))
  · simpa only [fill4_extends] using hr
  · exact fun i ↦ hcomplete.2 i false
  · exact hcomplete.2 0 true
  · intro v
    rw [hcomplete.1 v]
    exact ha v

end IntegrableSystems.BHCC.LayeredBackground
