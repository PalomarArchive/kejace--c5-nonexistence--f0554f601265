module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreCoordinates
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDifferenceDegree1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDifferenceDegree2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDifferenceDegree3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDifferenceDegree4
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDifferenceDegree5

/-! Actual MA_r(W) intersection with the symmetric tangent ideal, and eigen kills. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial Matrix
variable {K : Type*} [Field K] [CharZero K]

private def sigmaWitness0 (z : Fin 4 → K) : Fin 15 → K := ![0,0,0,0,0,z 1,z 1,z 0,0,0,0,0,z 2,z 2,z 3]

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis0_1 {P : MvPolynomial (Fin 15) K}
    (hP : MA W012 1 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K, eval y P = eigenForm0_1 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates012 hP
  obtain ⟨a, ha⟩ := difference_basis0_1 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness0 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis0_1

/-- The actual polynomial eigen-space vanishes in degree 1. -/
theorem ma_eigen0_1_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W012 1 P)
    (hz : rename sigma12Slot P = 0)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis0_1 hP hz
  have hzero := eigenForm0_1_zero hr hl a
    (fun x ↦ by simpa only [ha] using h0 x)
    (fun x ↦ by simpa only [ha] using h1 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm0_1]

#print axioms ma_eigen0_1_zero

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis0_2 {P : MvPolynomial (Fin 15) K}
    (hP : MA W012 2 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 7 → K, ∀ y : Fin 15 → K, eval y P = eigenForm0_2 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates012 hP
  obtain ⟨a, ha⟩ := difference_basis0_2 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness0 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis0_2

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis0_3 {P : MvPolynomial (Fin 15) K}
    (hP : MA W012 3 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 10 → K, ∀ y : Fin 15 → K, eval y P = eigenForm0_3 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates012 hP
  obtain ⟨a, ha⟩ := difference_basis0_3 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness0 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis0_3

/-- The actual polynomial eigen-space vanishes in degree 3. -/
theorem ma_eigen0_3_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W012 3 P)
    (hz : rename sigma12Slot P = 0)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis0_3 hP hz
  have hzero := eigenForm0_3_zero hr hl a
    (fun x ↦ by simpa only [ha] using h0 x)
    (fun x ↦ by simpa only [ha] using h1 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm0_3]

#print axioms ma_eigen0_3_zero

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis0_4 {P : MvPolynomial (Fin 15) K}
    (hP : MA W012 4 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 7 → K, ∀ y : Fin 15 → K, eval y P = eigenForm0_4 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates012 hP
  obtain ⟨a, ha⟩ := difference_basis0_4 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness0 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis0_4

/-- The actual polynomial eigen-space vanishes in degree 4. -/
theorem ma_eigen0_4_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W012 4 P)
    (hz : rename sigma12Slot P = 0)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis0_4 hP hz
  have hzero := eigenForm0_4_zero hr hl a
    (fun x ↦ by simpa only [ha] using h0 x)
    (fun x ↦ by simpa only [ha] using h1 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm0_4]

#print axioms ma_eigen0_4_zero

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis0_5 {P : MvPolynomial (Fin 15) K}
    (hP : MA W012 5 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K, eval y P = eigenForm0_5 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates012 hP
  obtain ⟨a, ha⟩ := difference_basis0_5 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness0 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis0_5

/-- The actual polynomial eigen-space vanishes in degree 5. -/
theorem ma_eigen0_5_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W012 5 P)
    (hz : rename sigma12Slot P = 0)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis0_5 hP hz
  have hzero := eigenForm0_5_zero hr hl a
    (fun x ↦ by simpa only [ha] using h0 x)
    (fun x ↦ by simpa only [ha] using h1 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm0_5]

#print axioms ma_eigen0_5_zero

private def sigmaWitness3 (z : Fin 4 → K) : Fin 15 → K := ![0,0,0,0,0,0,0,z 1,0,z 0,z 0,z 2,z 3,z 3,0]

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis3_1 {P : MvPolynomial (Fin 15) K}
    (hP : MA W234 1 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K, eval y P = eigenForm3_1 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates234 hP
  obtain ⟨a, ha⟩ := difference_basis3_1 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness3 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis3_1

/-- The actual polynomial eigen-space vanishes in degree 1. -/
theorem ma_eigen3_1_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W234 1 P)
    (hz : rename sigma12Slot P = 0)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis3_1 hP hz
  have hzero := eigenForm3_1_zero hr hl a
    (fun x ↦ by simpa only [ha] using h3 x)
    (fun x ↦ by simpa only [ha] using h4 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm3_1]

#print axioms ma_eigen3_1_zero

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis3_2 {P : MvPolynomial (Fin 15) K}
    (hP : MA W234 2 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 7 → K, ∀ y : Fin 15 → K, eval y P = eigenForm3_2 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates234 hP
  obtain ⟨a, ha⟩ := difference_basis3_2 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness3 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis3_2

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis3_3 {P : MvPolynomial (Fin 15) K}
    (hP : MA W234 3 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 10 → K, ∀ y : Fin 15 → K, eval y P = eigenForm3_3 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates234 hP
  obtain ⟨a, ha⟩ := difference_basis3_3 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness3 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis3_3

/-- The actual polynomial eigen-space vanishes in degree 3. -/
theorem ma_eigen3_3_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W234 3 P)
    (hz : rename sigma12Slot P = 0)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis3_3 hP hz
  have hzero := eigenForm3_3_zero hr hl a
    (fun x ↦ by simpa only [ha] using h3 x)
    (fun x ↦ by simpa only [ha] using h4 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm3_3]

#print axioms ma_eigen3_3_zero

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis3_4 {P : MvPolynomial (Fin 15) K}
    (hP : MA W234 4 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 7 → K, ∀ y : Fin 15 → K, eval y P = eigenForm3_4 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates234 hP
  obtain ⟨a, ha⟩ := difference_basis3_4 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness3 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis3_4

/-- The actual polynomial eigen-space vanishes in degree 4. -/
theorem ma_eigen3_4_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W234 4 P)
    (hz : rename sigma12Slot P = 0)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis3_4 hP hz
  have hzero := eigenForm3_4_zero hr hl a
    (fun x ↦ by simpa only [ha] using h3 x)
    (fun x ↦ by simpa only [ha] using h4 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm3_4]

#print axioms ma_eigen3_4_zero

/-- An arbitrary supported multiaffine homogeneous form in the tangent ideal
 has the exact saved difference-basis representation. -/
theorem ma_difference_basis3_5 {P : MvPolynomial (Fin 15) K}
    (hP : MA W234 5 P) (hz : rename sigma12Slot P = 0) :
    ∃ a : Fin 2 → K, ∀ y : Fin 15 → K, eval y P = eigenForm3_5 a y := by
  obtain ⟨Q, hQ, hh, hma⟩ := ma_coordinates234 hP
  obtain ⟨a, ha⟩ := difference_basis3_5 hh hma (by
    intro z
    have hv := congrArg (eval (sigmaWitness3 z)) hz
    rw [hQ, rename_rename, eval_rename, map_zero] at hv
    convert hv using 1
    apply congrArg (fun f : Fin 6 → K ↦ eval f Q)
    funext i
    fin_cases i <;> rfl)
  refine ⟨a, fun y ↦ ?_⟩
  rw [hQ, eval_rename]
  exact ha y

#print axioms ma_difference_basis3_5

/-- The actual polynomial eigen-space vanishes in degree 5. -/
theorem ma_eigen3_5_zero {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : MA W234 5 P)
    (hz : rename sigma12Slot P = 0)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P = 0 := by
  obtain ⟨a, ha⟩ := ma_difference_basis3_5 hP hz
  have hzero := eigenForm3_5_zero hr hl a
    (fun x ↦ by simpa only [ha] using h3 x)
    (fun x ↦ by simpa only [ha] using h4 x)
  apply MvPolynomial.funext
  intro y
  rw [ha, hzero]
  simp [eigenForm3_5]

#print axioms ma_eigen3_5_zero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
