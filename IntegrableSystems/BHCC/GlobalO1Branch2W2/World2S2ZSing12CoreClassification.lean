module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreDifferenceAssembly

/-! All-degree classification of the actual multiaffine polynomial eigen-spaces. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial Matrix
variable {K : Type*} [Field K] [CharZero K]

/-- Only degree two can support a nonzero eigenform in the symmetric tangent ideal. -/
theorem ma_eigen0_degree_two {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} {r : ℕ} (hpos : 1 ≤ r)
    (hP : MA W012 r P) (hn : P ≠ 0) (hz : rename sigma12Slot P = 0)
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    r = 2 := by
  have hcard : W012.card = 6 := by decide
  have hle := ma_degree_le hP hn
  rw [hcard] at hle
  interval_cases r
  all_goals first
    | rfl
    | omega
    | exact (hn (ma_eigen0_1_zero hr hl hP hz h0 h1)).elim
    | exact (hn (ma_eigen0_3_zero hr hl hP hz h0 h1)).elim
    | exact (hn (ma_eigen0_4_zero hr hl hP hz h0 h1)).elim
    | exact (hn (ma_eigen0_5_zero hr hl hP hz h0 h1)).elim
    | exact (hn (ma_six_restriction_zero012 hP sigma12Slot hz)).elim

private theorem eigen_sub0 (a b : Fin 7 → K) (c : K) (y : Fin 15 → K) :
    eigenForm0_2 (fun i ↦ a i - c * b i) y =
      eigenForm0_2 a y - c * eigenForm0_2 b y := by
  simp only [eigenForm0_2]
  ring

/-- The degree-two polynomial eigen-space is at most a line, including exceptional ratios. -/
theorem ma_eigen0_quadratic_line {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P Q : MvPolynomial (Fin 15) K} (hP : MA W012 2 P) (hQ : MA W012 2 Q)
    (hnQ : Q ≠ 0) (hzP : rename sigma12Slot P = 0) (hzQ : rename sigma12Slot Q = 0)
    (hp0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (hp1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (hq0 : ∀ x, eval (J rho 0 *ᵥ x) Q = lam * eval (J rho 2 *ᵥ x) Q)
    (hq1 : ∀ x, eval (J rho 1 *ᵥ x) Q = lam * eval (J rho 2 *ᵥ x) Q) :
    ∃ c : K, P = C c * Q := by
  obtain ⟨a, ha⟩ := ma_difference_basis0_2 hP hzP
  obtain ⟨b, hb⟩ := ma_difference_basis0_2 hQ hzQ
  have hb6 : b 6 ≠ 0 := by
    intro hf
    have hzero := eigenForm0_2_zero_of_free_zero hr hl b
      (fun x ↦ by simpa only [hb] using hq0 x)
      (fun x ↦ by simpa only [hb] using hq1 x) hf
    apply hnQ
    apply MvPolynomial.funext
    intro y
    rw [hb, hzero]
    simp [eigenForm0_2]
  let c := a 6 / b 6
  have hzero := eigenForm0_2_zero_of_free_zero hr hl (fun i ↦ a i - c * b i)
    (fun x ↦ by
      simp only [eigen_sub0, ← ha, ← hb, hp0, hq0]
      ring)
    (fun x ↦ by
      simp only [eigen_sub0, ← ha, ← hb, hp1, hq1]
      ring)
    (by dsimp [c]; field_simp [hb6] <;> ring)
  refine ⟨c, ?_⟩
  apply MvPolynomial.funext
  intro y
  rw [map_mul, eval_C, ha, hb]
  have hv := congrArg (fun v : Fin 7 → K ↦ eigenForm0_2 v y) hzero
  rw [eigen_sub0] at hv
  have hz : eigenForm0_2 (0 : Fin 7 → K) y = 0 := by simp [eigenForm0_2]
  exact sub_eq_zero.mp (hv.trans hz)

#print axioms ma_eigen0_degree_two
#print axioms ma_eigen0_quadratic_line

/-- Only degree two can support a nonzero eigenform in the symmetric tangent ideal. -/
theorem ma_eigen3_degree_two {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} {r : ℕ} (hpos : 1 ≤ r)
    (hP : MA W234 r P) (hn : P ≠ 0) (hz : rename sigma12Slot P = 0)
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    r = 2 := by
  have hcard : W234.card = 6 := by decide
  have hle := ma_degree_le hP hn
  rw [hcard] at hle
  interval_cases r
  all_goals first
    | rfl
    | omega
    | exact (hn (ma_eigen3_1_zero hr hl hP hz h3 h4)).elim
    | exact (hn (ma_eigen3_3_zero hr hl hP hz h3 h4)).elim
    | exact (hn (ma_eigen3_4_zero hr hl hP hz h3 h4)).elim
    | exact (hn (ma_eigen3_5_zero hr hl hP hz h3 h4)).elim
    | exact (hn (ma_six_restriction_zero234 hP sigma12Slot hz)).elim

private theorem eigen_sub3 (a b : Fin 7 → K) (c : K) (y : Fin 15 → K) :
    eigenForm3_2 (fun i ↦ a i - c * b i) y =
      eigenForm3_2 a y - c * eigenForm3_2 b y := by
  simp only [eigenForm3_2]
  ring

/-- The degree-two polynomial eigen-space is at most a line, including exceptional ratios. -/
theorem ma_eigen3_quadratic_line {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P Q : MvPolynomial (Fin 15) K} (hP : MA W234 2 P) (hQ : MA W234 2 Q)
    (hnQ : Q ≠ 0) (hzP : rename sigma12Slot P = 0) (hzQ : rename sigma12Slot Q = 0)
    (hp3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (hp4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (hq3 : ∀ x, eval (J rho 3 *ᵥ x) Q = lam * eval (J rho 2 *ᵥ x) Q)
    (hq4 : ∀ x, eval (J rho 4 *ᵥ x) Q = lam * eval (J rho 2 *ᵥ x) Q) :
    ∃ c : K, P = C c * Q := by
  obtain ⟨a, ha⟩ := ma_difference_basis3_2 hP hzP
  obtain ⟨b, hb⟩ := ma_difference_basis3_2 hQ hzQ
  have hb6 : b 6 ≠ 0 := by
    intro hf
    have hzero := eigenForm3_2_zero_of_free_zero hr hl b
      (fun x ↦ by simpa only [hb] using hq3 x)
      (fun x ↦ by simpa only [hb] using hq4 x) hf
    apply hnQ
    apply MvPolynomial.funext
    intro y
    rw [hb, hzero]
    simp [eigenForm3_2]
  let c := a 6 / b 6
  have hzero := eigenForm3_2_zero_of_free_zero hr hl (fun i ↦ a i - c * b i)
    (fun x ↦ by
      simp only [eigen_sub3, ← ha, ← hb, hp3, hq3]
      ring)
    (fun x ↦ by
      simp only [eigen_sub3, ← ha, ← hb, hp4, hq4]
      ring)
    (by dsimp [c]; field_simp [hb6] <;> ring)
  refine ⟨c, ?_⟩
  apply MvPolynomial.funext
  intro y
  rw [map_mul, eval_C, ha, hb]
  have hv := congrArg (fun v : Fin 7 → K ↦ eigenForm3_2 v y) hzero
  rw [eigen_sub3] at hv
  have hz : eigenForm3_2 (0 : Fin 7 → K) y = 0 := by simp [eigenForm3_2]
  exact sub_eq_zero.mp (hv.trans hz)

#print axioms ma_eigen3_degree_two
#print axioms ma_eigen3_quadratic_line

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
