module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1Defect
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1Good12
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepAllOrderDivAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank1Zero4AllDeg

/-!
# World II, stratum `(1,1)`: the defect identity at a generic bottom value (lane N11J)

Step (13.1 of `docs/conjectures/o1-branch2-world2.md`, Proposition 13.1, all orders at once) for the
5-cube based at the layered point `x = (x₀, x₁, x₂, x₃)` with `A(x) ≠ 0` (not on the pole), along
the straight formal path `ε η` of initial data. Write `Y = oneStepProfY P x 0` for the upper base
profile and `Ξ = defY P Y q` for the pure-lag defect of the top solve at `Y` in the coordinate
`q = lagW3 n₀` (`World2N1N1Defect`).

* **`defect_identity_generic`** (kernel-checked): if the homogeneous parts of `Ξ` of degree `< k`
  vanish, then for every `η` and all upper faces `j, l` with `j.succAbove n₀ = l.succAbove n₀`,
  the degree-`k` part `H` of `Ξ` satisfies `H(M̃_j(η)) = H(M̃_l(η))`, where `M̃_j(η)` reads the
  datum `η (up j v)` at the vertices of weight `≤ 2` and the first-order coefficient
  `θ_m(η) = [ε] z_m` of the lower solve `z_m = genLowerZ P x (ε η) m` at `lagW3 n`,
  `m = j.succAbove n` (`PoleJetGood.mt`).

Proof: the general formal-curve cross identity `allDeg_oneStep_general_series_cross_eq` and
`defect_transfer`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

variable {K : Type*} [Field K]

/-- The constant term of the top solve, shifted to the base profile `Y`. -/
def bsY (P : MvPolynomial (Vertex 4) K) (Y : Vertex 4 → K) : MvPolynomial (Vertex 4) K :=
  shiftPolyBT Y (killVarBT top4V P)

/-- The slope of the top solve, shifted to the base profile `Y`. -/
def asY (P : MvPolynomial (Vertex 4) K) (Y : Vertex 4 → K) : MvPolynomial (Vertex 4) K :=
  shiftPolyBT Y (pderiv top4V P)

/-- The pure-lag defect of the top solve of `P` at `Y` in the coordinate `q`. -/
def defY (P : MvPolynomial (Vertex 4) K) (Y : Vertex 4 → K) (q : Vertex 4) :
    MvPolynomial (Vertex 4) K :=
  defectPoly q (bsY P Y) (asY P Y)

/-- The straight formal path `ε η` of initial data. -/
def etaSer (η : Vertex 5 → K) : InitialVertex 4 → PowerSeries K :=
  fun M ↦ PowerSeries.C (η M.1) * PowerSeries.X

/-- The first-order coefficient of the lower solve of face `m` along `ε η`. -/
def theta1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5) : K :=
  PowerSeries.coeff 1 (genLowerZ P x (etaSer η) m)

theorem eval_shiftPolyBT_eq (Y y : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    eval y (shiftPolyBT Y F) = eval (fun v ↦ y v + Y v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [eval₂_add, map_add, hp, hr]
  | mul_X p v ih => simp only [eval₂_mul, map_mul, ih, eval₂_X, eval_X, eval_C, map_add]

private theorem wt_ins_true (j : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth j true v : Vertex 5) = Cube.weight v + 1 := by
  revert j v; decide

private theorem miss_ins_true (j : Fin 5) (v : Vertex 4) (h : Cube.weight v = 3) :
    missCoord (Fin.insertNth j true v) = j.succAbove (PoleJetGood.lagIdx v) := by
  revert j v; decide

private theorem eq_top_of_wt4 (v : Vertex 4) (h : Cube.weight v + 1 ≥ 5) : v = top4V := by
  revert v; decide

private theorem wt_lagW3 (n : Fin 4) : Cube.weight (lagW3 n) = 3 := by
  revert n; decide

private theorem lagIdx_lagW3 (n : Fin 4) : PoleJetGood.lagIdx (lagW3 n) = n := by
  revert n; decide

/-- The first-order coefficients of the upper-face profile along `ε η`. -/
theorem coeff_one_genUpSer_sub {P : MvPolynomial (Vertex 4) K} (x : Fin 4 → K)
    (η : Vertex 5 → K) (Y : Vertex 4 → K) (j : Fin 5) (v : Vertex 4) :
    PowerSeries.coeff 1 (genUpSer P x (etaSer η) j 0 v - PowerSeries.C (Y v)) =
      PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 P x e m) j η v := by
  have hC1 : ∀ c : K, PowerSeries.coeff 1 (PowerSeries.C c) = 0 := fun c ↦ by
    rw [PowerSeries.coeff_C]; simp
  rw [map_sub, hC1, sub_zero]
  have hw := wt_ins_true j v
  by_cases hvt : v = top4V
  · subst hvt
    have hw5 : Cube.weight (Fin.insertNth j true top4V : Vertex 5) = 5 := by rw [wt_ins_true]; decide
    unfold genUpSer PoleJetGood.mt
    rw [dif_neg (by omega), if_neg (by omega), if_pos (show top4V = PoleJetGood.top4 from rfl)]
    exact hC1 0
  · have hvt' : v ≠ PoleJetGood.top4 := hvt
    by_cases h3 : Cube.weight v = 3
    · unfold genUpSer PoleJetGood.mt
      rw [dif_neg (by omega), if_pos (by omega), if_neg hvt', if_pos h3,
        miss_ins_true j v h3]
      rfl
    · have h4 : Cube.weight v ≠ 4 := fun h ↦ hvt (eq_top_of_wt4 v (by omega))
      have hle := Cube.CountingCompletion.weight_le v
      unfold genUpSer PoleJetGood.mt
      rw [dif_pos (by omega), if_neg hvt', if_neg h3, map_add, hC1, zero_add, etaSer]
      simp [PowerSeries.coeff_C_mul, PoleJetGood.up]

/-- **The defect identity at a generic bottom value.** -/
theorem defect_identity_generic [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hAY : MvPolynomial.eval (oneStepProfY P x 0) (pderiv top4V P) ≠ 0)
    (n₀ : Fin 4) (k : ℕ)
    (hk : ∀ m < k, homogPartBT m (defY P (oneStepProfY P x 0) (lagW3 n₀)) = 0)
    (η : Vertex 5 → K) (j l : Fin 5) (hjl : j.succAbove n₀ = l.succAbove n₀) :
    MvPolynomial.eval (PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 P x e m) j η)
        (homogPartBT k (defY P (oneStepProfY P x 0) (lagW3 n₀))) =
      MvPolynomial.eval (PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 P x e m) l η)
        (homogPartBT k (defY P (oneStepProfY P x 0) (lagW3 n₀))) := by
  classical
  set Y := oneStepProfY P x 0 with hY
  set u := etaSer η with hu
  have hu0 : ∀ M, PowerSeries.coeff 0 (u M) = 0 := fun M ↦ by
    simp [hu, etaSer]
  let d : Fin 5 → Vertex 4 → PowerSeries K := fun i v ↦ genUpSer P x u i 0 v - PowerSeries.C (Y v)
  have hd0 : ∀ i v, PowerSeries.coeff 0 (d i v) = 0 := fun i v ↦ by
    simp only [d, map_sub, coeff_zero_genUpSer hMA hΔ hα hA hu0, PowerSeries.coeff_zero_C, hY,
      sub_self]
  have hdY : ∀ i, genUpSer P x u i 0 = fun v ↦ PowerSeries.C (Y v) + d i v := fun i ↦ by
    funext v; simp [d]
  have htop : ∀ i, genUpSer P x u i 0 top4V = 0 := fun i ↦ by
    unfold genUpSer
    have hw : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
      rw [wt_ins_true]; decide
    rw [dif_neg (by omega), if_neg (by omega), map_zero]
  have hB : ∀ i, eval₂ PowerSeries.C (genUpSer P x u i 0) P =
      eval₂ PowerSeries.C (d i) (bsY P Y) := fun i ↦ by
    have h1 : eval₂ PowerSeries.C (genUpSer P x u i 0) (killVarBT top4V P) =
        eval₂ PowerSeries.C (genUpSer P x u i 0) P := by
      rw [eval₂_killVarBT]
      congr 1
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [update_self, htop]
      · rw [update_of_ne hv]
    rw [← h1, bsY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
  have hAs : ∀ i, eval₂ PowerSeries.C (genUpSer P x u i 0) (pderiv top4V P) =
      eval₂ PowerSeries.C (d i) (asY P Y) := fun i ↦ by
    rw [asY, ← eval₂_PS_eq_shiftPolyBT, ← hdY]
  have hcross := allDeg_oneStep_general_series_cross_eq hMA hc hA u hu0 j l 0
  unfold genUpBSer genUpASer at hcross
  rw [hB, hB, hAs, hAs] at hcross
  have hq : d j (lagW3 n₀) = d l (lagW3 n₀) := by
    simp only [d]
    congr 1
    unfold genUpSer
    have hw : ∀ i : Fin 5, Cube.weight (Fin.insertNth i true (lagW3 n₀) : Vertex 5) = 4 := by
      intro i; rw [wt_ins_true, wt_lagW3]
    rw [dif_neg (by rw [hw j]; omega), if_pos (hw j), dif_neg (by rw [hw l]; omega),
      if_pos (hw l), miss_ins_true j _ (wt_lagW3 n₀), miss_ins_true l _ (wt_lagW3 n₀),
      lagIdx_lagW3, hjl]
  have hA0 : MvPolynomial.eval 0 (asY P Y) ≠ 0 := by
    rw [asY, eval_shiftPolyBT_eq]
    simpa using hAY
  have h := defect_transfer (lagW3 n₀) (bsY P Y) (asY P Y) k hk (d j) (d l) (hd0 j) (hd0 l) hq
    hcross hA0
  have hfun : ∀ i, (fun v ↦ PowerSeries.coeff 1 (d i v)) =
      PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 P x e m) i η := fun i ↦ by
    funext v; exact coeff_one_genUpSer_sub x η Y i v
  rw [hfun, hfun] at h
  exact h

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
