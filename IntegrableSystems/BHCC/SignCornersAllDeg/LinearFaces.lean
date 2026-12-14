module

public import IntegrableSystems.BHCC.SignCornersAllDeg.Defs
public import IntegrableSystems.BHCC.AllMinusAllDeg.LinearFaces

/-!
# Sign-parametrized linear 5-cube faces, defect operator, symmetries, and odd-degree sign-twist duality

For every sign corner `s : Fin 4 → Bool`:
1. Defines the unique linear 5-cube solution `linSolSign s z : Vertex 5 → R` solving
   `∑ v, signGrad s v * x (Fin.insertNth i b v) = 0` on all ten 4-faces, with lower/upper
   restrictions `linLowerSign s z j`, `linUpperSign s z i`, uniqueness `linSolSign_unique`,
   and constant-shift equivariance `linSolSign_add_const` whenever `sMixed s`.
2. Defines the consecutive-difference defect operator for `m : Fin 4`:
   `defectSign s P z m = (P(U_m) - P(U_{m+1})) + signVal (s m) * (P(L_m) - P(L_{m+1}))`.
3. Proves:
   - Translation lowering `defectSign_delta_of_zero` (for every `sMixed s`);
   - Antipodal invariance `defectSign_rename_anti4` (for ALL 16 sign corners `s`!);
   - Reversal invariance `defectSign_rename_rev4` (whenever `sRev s = s`);
   - Exact odd-degree sign-twist duality `defectSign_sNeg_of_odd`: for EVERY odd `d`,
     `defectSign (sNeg s) F = 0 ↔ defectSign s (signTwist F) = 0`, transporting degree-3 kernel
     and all odd higher-degree injectivities (`d = 5, 7, 9, 11, 13, 15`) from `s` to `sNeg s`
     with ZERO extra certificates!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.SignCornersAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg

section SignLinear

variable {R : Type*} [CommRing R]

/-- Lower-face top vertex value at face `j : Fin 5` for sign corner `s`. -/
def linLowerTopS (s : Fin 4 → Bool) (z : InitialData 4 R) (j : Fin 5) : R :=
  -∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
    signGrad s v * (if h : weight (Fin.insertNth j false v) < 4 then z ⟨_, h⟩ else 0)

/-- Extension of initial data `z` to all vertices of weight `≤ 4` on the 5-cube. -/
def linExt1S (s : Fin 4 → Bool) (z : InitialData 4 R) (x : Vertex 5) : R :=
  if h : weight x < 4 then z ⟨x, h⟩
  else if weight x = 4 then linLowerTopS s z (missCoord x)
  else 0

/-- Upper-face top vertex value at face `i : Fin 5` for sign corner `s`. -/
def linUpperTopS (s : Fin 4 → Bool) (z : InitialData 4 R) (i : Fin 5) : R :=
  -∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
    signGrad s v * linExt1S s z (Fin.insertNth i true v)

/-- Unique linear 5-cube solution for sign corner `s`. -/
def linSolS (s : Fin 4 → Bool) (z : InitialData 4 R) (x : Vertex 5) : R :=
  if x = top5V then linUpperTopS s z 0 else linExt1S s z x

/-- Lower face `j` of `linSolS s z`. -/
def linLowerS (s : Fin 4 → Bool) (z : InitialData 4 R) (j : Fin 5) : Vertex 4 → R :=
  fun v ↦ linSolS s z (Fin.insertNth j false v)

/-- Upper face `i` of `linSolS s z`. -/
def linUpperS (s : Fin 4 → Bool) (z : InitialData 4 R) (i : Fin 5) : Vertex 4 → R :=
  fun v ↦ linSolS s z (Fin.insertNth i true v)

private theorem succAbove_succ_eq_castSucc' {k m : Fin 4} (hmk : m ≠ k) :
    k.succ.succAbove m = k.castSucc.succAbove m := by
  revert k m hmk; decide

private theorem insertNth_castSucc_succ_eq_of_eq' (k : Fin 4) (b : Bool) (v : Vertex 4)
    (hv : v k = b) :
    (Fin.insertNth k.castSucc b v : Vertex 5) = Fin.insertNth k.succ b v := by
  funext j
  by_cases hj0 : j = k.castSucc
  · subst hj0; rw [Fin.insertNth_apply_same]
    have hp : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove]
    rw [← hp, Fin.insertNth_apply_succAbove, hv]
  · by_cases hj1 : j = k.succ
    · subst hj1; rw [Fin.insertNth_apply_same]
      have hp : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
      rw [← hp, Fin.insertNth_apply_succAbove, hv]
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj0
      have hmk : m ≠ k := fun h ↦ hj1 (by rw [← hm, h]; simp [Fin.succAbove])
      rw [← hm, Fin.insertNth_apply_succAbove, ← succAbove_succ_eq_castSucc' hmk,
        Fin.insertNth_apply_succAbove]

private theorem insertNth_castSucc_true_eq_succ_false' (k : Fin 4) (v : Vertex 4)
    (hv : v k = false) :
    (Fin.insertNth k.castSucc true v : Vertex 5) =
      Fin.insertNth (α := fun _ ↦ Bool) k.succ false (Function.update v k true) := by
  funext j
  by_cases hj0 : j = k.castSucc
  · subst hj0; rw [Fin.insertNth_apply_same]
    have hp : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove]
    rw [← hp, Fin.insertNth_apply_succAbove, Function.update_self]
  · by_cases hj1 : j = k.succ
    · subst hj1; rw [Fin.insertNth_apply_same]
      have hp : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
      rw [← hp, Fin.insertNth_apply_succAbove, hv]
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj0
      have hmk : m ≠ k := fun h ↦ hj1 (by rw [← hm, h]; simp [Fin.succAbove])
      rw [← hm, Fin.insertNth_apply_succAbove, ← succAbove_succ_eq_castSucc' hmk,
        Fin.insertNth_apply_succAbove, Function.update_of_ne hmk]

private theorem insertNth_succ_true_eq_castSucc_false' (k : Fin 4) (v : Vertex 4)
    (hv : v k = false) :
    (Fin.insertNth k.succ true v : Vertex 5) =
      Fin.insertNth (α := fun _ ↦ Bool) k.castSucc false (Function.update v k true) := by
  funext j
  by_cases hj0 : j = k.castSucc
  · subst hj0; rw [Fin.insertNth_apply_same]
    have hp : k.succ.succAbove k = k.castSucc := by simp [Fin.succAbove]
    rw [← hp, Fin.insertNth_apply_succAbove, hv]
  · by_cases hj1 : j = k.succ
    · subst hj1; rw [Fin.insertNth_apply_same]
      have hp : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
      rw [← hp, Fin.insertNth_apply_succAbove, Function.update_self]
    · obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hj0
      have hmk : m ≠ k := fun h ↦ hj1 (by rw [← hm, h]; simp [Fin.succAbove])
      rw [← hm, Fin.insertNth_apply_succAbove, ← succAbove_succ_eq_castSucc' hmk,
        Fin.insertNth_apply_succAbove, Function.update_of_ne hmk]

private theorem signGrad_update_true' (s : Fin 4 → Bool) (k : Fin 4) (v : Vertex 4)
    (hv : v k = false) :
    signGrad (R := R) s v = signVal (s k) * signGrad s (Function.update v k true) := by
  unfold signGrad
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  simp only [hv, ite_true, Function.update_self, Bool.true_eq_false, ite_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem sum_false_upper_eq' (s : Fin 4 → Bool) (z : InitialData 4 R) (k : Fin 4)
    (i₀ i₁ : Fin 5)
    (hswap : ∀ v : Vertex 4, v k = false →
      (Fin.insertNth i₀ true v : Vertex 5) =
        Fin.insertNth (α := fun _ ↦ Bool) i₁ false (Function.update v k true)) :
    (∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v k = false),
      signGrad s v * linExt1S s z (Fin.insertNth i₀ true v)) =
    -signVal (s k) *
      ∑ u ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun u ↦ u k = false),
        signGrad s u * linExt1S s z (Fin.insertNth i₁ false u) := by
  classical
  let vk : Vertex 4 := Function.update top4V k false
  have hvk_mem : vk ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v k = false) := by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, vk, Function.update_self]
    intro h; have := congrFun h k; simp [top4V] at this
  have hvk_upd : Function.update vk k true = top4V := by
    funext j; by_cases hj : j = k
    · subst hj; simp [vk, top4V]
    · simp [vk, hj, top4V]
  have hvk_grad : signGrad (R := R) s vk = signVal (s k) := by
    rw [signGrad_update_true' s k vk (by simp [vk]), hvk_upd, signGrad_top4V, mul_one]
  have hvk_ext : linExt1S s z (Fin.insertNth i₀ true vk) = linLowerTopS s z i₁ := by
    rw [hswap vk (by simp [vk]), hvk_upd]
    simp [linExt1S, weight_insertNth_false_top, missCoord_insertNth_false_top]
  rw [← Finset.add_sum_erase _ _ hvk_mem, hvk_grad, hvk_ext]
  have hbij :
      ∑ v ∈ (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v k = false)).erase vk,
        signGrad s v * linExt1S s z (Fin.insertNth i₀ true v) =
      signVal (s k) *
        ∑ u ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun u ↦ u k = true),
          signGrad s u * linExt1S s z (Fin.insertNth i₁ false u) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun v _ ↦ Function.update v k true) ?_ ?_ ?_ ?_
    · intro v hv
      have hne_vk : v ≠ vk := Finset.ne_of_mem_erase hv
      have hvk_f : v k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Function.update_self]
      intro h; apply hne_vk
      funext j; by_cases hj : j = k
      · subst hj; simp [vk, hvk_f]
      · have := congrFun h j; simpa [vk, hj] using this
    · intro v1 hv1 v2 hv2 heq
      have h1 : v1 k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv1)).2
      have h2 : v2 k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv2)).2
      funext j; by_cases hj : j = k
      · subst hj; rw [h1, h2]
      · have := congrFun heq j; simpa [hj] using this
    · intro u hu
      have hne_top : u ≠ top4V := (Finset.mem_erase.mp (Finset.mem_filter.mp hu).1).1
      have huk : u k = true := (Finset.mem_filter.mp hu).2
      refine ⟨Function.update u k false, ?_, ?_⟩
      · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, Function.update_self]
        refine ⟨fun h ↦ hne_top ?_, fun h ↦ ?_⟩
        · funext j; by_cases hj : j = k
          · subst hj; simp [top4V, huk]
          · have := congrFun h j; simpa [vk, hj] using this
        · have := congrFun h k; simp [top4V] at this
      · funext j; by_cases hj : j = k
        · subst hj; simp [huk]
        · simp [hj]
    · intro v hv
      have hvk_f : v k = false := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
      rw [signGrad_update_true' s k v hvk_f, hswap v hvk_f, mul_assoc]
  rw [hbij]
  have hlow_eq : linLowerTopS s z i₁ =
      -∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        signGrad s u * linExt1S s z (Fin.insertNth i₁ false u) := by
    unfold linLowerTopS; congr 1
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hlt := lower4_of_ne_top i₁ (Finset.ne_of_mem_erase hu)
    simp [linExt1S, hlt]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset (Vertex 4)).erase top4V) (fun u ↦ u k = true)
    (fun u ↦ signGrad s u * linExt1S s z (Fin.insertNth i₁ false u))).symm
  have hnot_eq : ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun u ↦ ¬ u k = true) =
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun u ↦ u k = false) := by
    ext u; simp
  rw [hnot_eq] at hsplit
  rw [hlow_eq, hsplit]; ring

theorem linUpperTopS_agree (s : Fin 4 → Bool) (z : InitialData 4 R) (i : Fin 5) :
    linUpperTopS s z i = linUpperTopS s z 0 := by
  have hstep : ∀ k : Fin 4, linUpperTopS s z k.succ = linUpperTopS s z k.castSucc := by
    intro k
    unfold linUpperTopS; congr 1
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Vertex 4)).erase top4V) (fun v ↦ v k = true)
      (fun v ↦ signGrad s v * linExt1S s z (Fin.insertNth k.succ true v))).symm
    have hsplit0 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Vertex 4)).erase top4V) (fun v ↦ v k = true)
      (fun v ↦ signGrad s v * linExt1S s z (Fin.insertNth k.castSucc true v))).symm
    have hnot_eq : ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ ¬ v k = true) =
        ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v k = false) := by
      ext v; simp
    rw [hnot_eq] at hsplit1 hsplit0
    rw [hsplit1, hsplit0]
    congr 1
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [insertNth_castSucc_succ_eq_of_eq' k true v (Finset.mem_filter.mp hv).2]
    · rw [sum_false_upper_eq' s z k k.succ k.castSucc (insertNth_succ_true_eq_castSucc_false' k),
        sum_false_upper_eq' s z k k.castSucc k.succ (insertNth_castSucc_true_eq_succ_false' k)]
      congr 1
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [insertNth_castSucc_succ_eq_of_eq' k false u (Finset.mem_filter.mp hu).2]
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih => exact (hstep k).trans ih

theorem linExt1S_initial (s : Fin 4 → Bool) (z : InitialData 4 R) (v : InitialVertex 4) :
    linExt1S s z v.val = z v := by
  simp [linExt1S, v.2]

theorem linExt1S_lowerTop (s : Fin 4 → Bool) (z : InitialData 4 R) (j : Fin 5) :
    linExt1S s z (Fin.insertNth j false top4V) = linLowerTopS s z j := by
  simp [linExt1S, weight_insertNth_false_top, missCoord_insertNth_false_top]

theorem linSolS_initial (s : Fin 4 → Bool) (z : InitialData 4 R) (v : InitialVertex 4) :
    linSolS s z v.val = z v := by
  have hne : v.val ≠ top5V := fun h ↦ by have hv := v.2; rw [h, weight_top5] at hv; omega
  simp [linSolS, hne, linExt1S_initial]

theorem linSolS_lowerTop (s : Fin 4 → Bool) (z : InitialData 4 R) (j : Fin 5) :
    linSolS s z (Fin.insertNth j false top4V) = linLowerTopS s z j := by
  have hne : Fin.insertNth j false top4V ≠ top5V := fun h ↦ by
    have := congrFun h j; simp [top5V] at this
  simp [linSolS, hne, linExt1S_lowerTop]

theorem linSolS_top5 (s : Fin 4 → Bool) (z : InitialData 4 R) :
    linSolS s z top5V = linUpperTopS s z 0 := by
  simp [linSolS]

theorem linSolS_face (s : Fin 4 → Bool) (z : InitialData 4 R) (i : Fin 5) (b : Bool) :
    ∑ v : Vertex 4, signGrad s v * linSolS s z (Fin.insertNth i b v) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), signGrad_top4V, one_mul]
  cases b with
  | false =>
    rw [linSolS_lowerTop]
    have hrest : ∑ v ∈ Finset.univ.erase top4V, signGrad s v * linSolS s z (Fin.insertNth i false v) =
        -linLowerTopS s z i := by
      unfold linLowerTopS; rw [neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlt : weight (Fin.insertNth i false v) < 4 := lower4_of_ne_top i (Finset.ne_of_mem_erase hv)
      rw [dite_eq_left hlt, linSolS_initial s z ⟨_, hlt⟩]
    rw [hrest, add_neg_cancel]
  | true =>
    have htop_eq : Fin.insertNth i true top4V = top5V := by revert i; decide
    rw [htop_eq, linSolS_top5, ← linUpperTopS_agree s z i]
    have hrest : ∑ v ∈ Finset.univ.erase top4V, signGrad s v * linSolS s z (Fin.insertNth i true v) =
        -linUpperTopS s z i := by
      unfold linUpperTopS; rw [neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne5 : Fin.insertNth i true v ≠ top5V := fun h ↦
        (Finset.ne_of_mem_erase hv) ((insertNth_eq_top5_iff i true v).mp h).2
      simp [linSolS, hne5]
    rw [hrest, add_neg_cancel]

theorem linSolS_unique {s : Fin 4 → Bool} {z : InitialData 4 R} {w : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, w v.val = z v)
    (hlow : ∀ j : Fin 5, ∑ v : Vertex 4, signGrad s v * w (Fin.insertNth j false v) = 0)
    (hup0 : ∑ v : Vertex 4, signGrad s v * w (Fin.insertNth 0 true v) = 0) :
    w = linSolS s z := by
  have hlowTop : ∀ j : Fin 5, w (Fin.insertNth j false top4V) = linLowerTopS s z j := by
    intro j
    have hj := hlow j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), signGrad_top4V, one_mul] at hj
    have hsum : ∑ v ∈ Finset.univ.erase top4V, signGrad s v * w (Fin.insertNth j false v) =
        -linLowerTopS s z j := by
      unfold linLowerTopS; rw [neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlt := lower4_of_ne_top j (Finset.ne_of_mem_erase hv)
      rw [dite_eq_left hlt, hinit ⟨_, hlt⟩]
    rw [hsum] at hj
    linear_combination hj
  have hext : ∀ x : Vertex 5, x ≠ top5V → w x = linExt1S s z x := by
    intro x hx
    rcases weight_cases x with hlt | h4 | htop
    · rw [linExt1S_initial s z ⟨x, hlt⟩, hinit ⟨x, hlt⟩]
    · rw [eq_insertNth_missCoord x h4, hlowTop, linExt1S_lowerTop]
    · exact absurd htop hx
  funext x
  by_cases hx : x = top5V
  · subst hx
    rw [linSolS_top5]
    have h0 := hup0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), signGrad_top4V, one_mul] at h0
    have htop0 : Fin.insertNth (0 : Fin 5) true top4V = top5V := by decide
    rw [htop0] at h0
    have hsum : ∑ v ∈ Finset.univ.erase top4V, signGrad s v * w (Fin.insertNth 0 true v) =
        -linUpperTopS s z 0 := by
      unfold linUpperTopS; rw [neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne5 : Fin.insertNth (0 : Fin 5) true v ≠ top5V := fun h ↦
        (Finset.ne_of_mem_erase hv) ((insertNth_eq_top5_iff 0 true v).mp h).2
      rw [hext _ hne5]
    rw [hsum] at h0
    linear_combination h0
  · rw [linSolS, ite_eq_right hx, hext x hx]

theorem linSolS_zero (s : Fin 4 → Bool) (x : Vertex 5) :
    linSolS (R := R) s 0 x = 0 := by
  have h : (0 : Vertex 5 → R) = linSolS s 0 :=
    linSolS_unique (fun _ ↦ rfl) (fun _ ↦ by simp) (by simp)
  exact (congrFun h x).symm

theorem linSolS_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Fin 4 → Bool)
    (z : InitialData 4 R) (x : Vertex 5) :
    φ (linSolS s z x) = linSolS s (fun v ↦ φ (z v)) x := by
  have h : (fun w ↦ φ (linSolS s z w)) = linSolS s (fun v ↦ φ (z v)) := by
    refine linSolS_unique (fun v ↦ by simp [linSolS_initial]) (fun j ↦ ?_) ?_
    · have := congrArg φ (linSolS_face s z j false)
      simpa only [map_sum, map_mul, map_zero, signGrad_map] using this
    · have := congrArg φ (linSolS_face s z 0 true)
      simpa only [map_sum, map_mul, map_zero, signGrad_map] using this
  exact congrFun h x

theorem linLowerS_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Fin 4 → Bool)
    (z : InitialData 4 R) (j : Fin 5) (v : Vertex 4) :
    φ (linLowerS s z j v) = linLowerS s (fun u ↦ φ (z u)) j v :=
  linSolS_map φ s z (Fin.insertNth j false v)

theorem linUpperS_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Fin 4 → Bool)
    (z : InitialData 4 R) (i : Fin 5) (v : Vertex 4) :
    φ (linUpperS s z i v) = linUpperS s (fun u ↦ φ (z u)) i v :=
  linSolS_map φ s z (Fin.insertNth i true v)

/-- Constant-shift equivariance of `linSolS s` at every mixed sign corner `s`. -/
theorem linSolS_add_const {s : Fin 4 → Bool} (hm : sMixed s)
    (z : InitialData 4 R) (c : R) (x : Vertex 5) :
    linSolS s (fun v ↦ z v + c) x = linSolS s z x + c := by
  have h : (fun w ↦ linSolS s z w + c) = linSolS s (fun v ↦ z v + c) := by
    refine linSolS_unique (fun v ↦ by simp [linSolS_initial]) (fun j ↦ ?_) ?_
    · simp only [mul_add, Finset.sum_add_distrib, linSolS_face, zero_add, ← Finset.sum_mul,
        sum_signGrad_eq_zero hm, zero_mul]
    · simp only [mul_add, Finset.sum_add_distrib, linSolS_face, zero_add, ← Finset.sum_mul,
        sum_signGrad_eq_zero hm, zero_mul]
  exact (congrFun h x).symm

/-- Linear face sum on a lower face when all initial vertices vanish. -/
theorem sum_lowerS_of_initial_zero (s : Fin 4 → Bool) {δ : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, δ v.val = 0) (j : Fin 5) :
    ∑ v : Vertex 4, signGrad s v * δ (Fin.insertNth j false v) =
      δ (Fin.insertNth j false top4V) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), signGrad_top4V, one_mul]
  have hzero : ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
      signGrad s v * δ (Fin.insertNth j false v) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [hinit ⟨_, lower4_of_ne_top j (Finset.ne_of_mem_erase hv)⟩, mul_zero]
  rw [hzero, add_zero]

/-- Linear face sum on an upper face when all initial vertices vanish. -/
theorem sum_upperS_of_initial_zero (s : Fin 4 → Bool) {δ : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, δ v.val = 0) (i : Fin 5) :
    ∑ v : Vertex 4, signGrad s v * δ (Fin.insertNth i true v) =
      δ top5V + ∑ k : Fin 4, signVal (s k) * δ (Fin.insertNth (i.succAbove k) false top4V) := by
  classical
  let topSet : Finset (Vertex 4) := insert top4V (Finset.univ.image fun k : Fin 4 ↦ Function.update top4V k false)
  have hrest_zero : ∀ v : Vertex 4, v ∉ topSet → weight (Fin.insertNth i true v) < 4 := by
    intro v hv
    have hv_ne_top : v ≠ top4V := fun h ↦ hv (h ▸ Finset.mem_insert_self _ _)
    have hv_ne_k : ∀ k : Fin 4, v ≠ Function.update top4V k false := fun k h ↦
      hv (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.symm⟩))
    have hw_lt3 : weight v < 3 := by
      have hw_le4 : weight v ≤ 4 := by
        calc weight v ≤ Fintype.card (Fin 4) := Finset.card_le_univ _
          _ = 4 := by decide
      by_contra hge
      have hcases : weight v = 3 ∨ weight v = 4 := by omega
      rcases hcases with h3 | h4
      · have hfc : (Finset.univ.filter fun k : Fin 4 ↦ v k = false).card = 1 := by
          have hdisj : Disjoint (Finset.univ.filter fun k : Fin 4 ↦ v k = true)
              (Finset.univ.filter fun k : Fin 4 ↦ v k = false) := by
            rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
          have hunion : (Finset.univ.filter fun k : Fin 4 ↦ v k = true) ∪
              (Finset.univ.filter fun k : Fin 4 ↦ v k = false) = Finset.univ := by
            ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            cases v k <;> simp
          have hsum := Finset.card_union_of_disjoint hdisj
          rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
          change 4 = weight v + _ at hsum; omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hfc
        apply hv_ne_k k
        funext j
        by_cases hjk : j = k
        · subst hjk
          have hmem : j ∈ Finset.univ.filter (fun m : Fin 4 ↦ v m = false) := by rw [hk]; simp
          simp [(Finset.mem_filter.mp hmem).2]
        · simp only [Function.update_of_ne hjk, top4V]
          by_contra hnf
          have hf : v j = false := Bool.eq_false_iff.mpr hnf
          have hmem : j ∈ ({k} : Finset (Fin 4)) := by rw [← hk]; simp [hf]
          exact hjk (Finset.mem_singleton.mp hmem)
      · apply hv_ne_top
        funext j
        have hall : Finset.univ.filter (fun m : Fin 4 ↦ v m = true) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa [weight] using h4)
        have hj : j ∈ Finset.univ.filter (fun m : Fin 4 ↦ v m = true) := by rw [hall]; simp
        exact (Finset.mem_filter.mp hj).2
    rw [weight_insertNth_true]; omega
  rw [← Finset.sum_subset (Finset.subset_univ topSet) (fun v _ hv ↦ by
    rw [hinit ⟨_, hrest_zero v hv⟩, mul_zero])]
  have htop_not_mem : top4V ∉ Finset.univ.image (fun k : Fin 4 ↦ Function.update top4V k false) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k h; have := congrFun h k; simp [top4V] at this
  rw [Finset.sum_insert htop_not_mem, signGrad_top4V, one_mul]
  have htop_ins : Fin.insertNth i true top4V = top5V := by revert i; decide
  rw [htop_ins]
  congr 1
  rw [Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hgrad : signGrad (R := R) s (Function.update top4V k false) = signVal (s k) := by
      have hupd : Function.update (Function.update top4V k false) k true = top4V := by
        funext j; by_cases hj : j = k <;> simp [hj, top4V]
      rw [signGrad_update_true' s k _ (by simp), hupd, signGrad_top4V, mul_one]
    have hins : ∀ (i' : Fin 5) (k' : Fin 4),
        (Fin.insertNth i' true (Function.update top4V k' false) : Vertex 5) =
          Fin.insertNth (α := fun _ ↦ Bool) (i'.succAbove k') false top4V := by decide
    rw [hgrad, hins i k]
  · intro k1 _ k2 _ heq
    by_contra hne
    have := congrFun heq k1
    simp [Function.update_self, Function.update_of_ne hne, top4V] at this

/-! ## Consecutive-difference defect operator `defectSign s` -/

/-- Consecutive-difference defect operator for sign corner `s`:
`(P(U_m) - P(U_{m+1})) + signVal (s m) * (P(L_m) - P(L_{m+1}))` for `m : Fin 4`. -/
def defectSign (s : Fin 4 → Bool) (P : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (m : Fin 4) : R :=
  (eval (linUpperS s z m.castSucc) P - eval (linUpperS s z m.succ) P) +
  signVal (s m) * (eval (linLowerS s z m.castSucc) P - eval (linLowerS s z m.succ) P)

@[simp] theorem defectSign_zero (s : Fin 4 → Bool) (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (0 : MvPolynomial (Vertex 4) R) z m = 0 := by simp [defectSign]

theorem defectSign_add (s : Fin 4 → Bool) (P Q : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (P + Q) z m = defectSign s P z m + defectSign s Q z m := by
  simp only [defectSign, map_add]; ring

theorem defectSign_sub (s : Fin 4 → Bool) (P Q : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (P - Q) z m = defectSign s P z m - defectSign s Q z m := by
  simp only [defectSign, map_sub]; ring

theorem defectSign_neg (s : Fin 4 → Bool) (P : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (-P) z m = -defectSign s P z m := by
  simp only [defectSign, map_neg]; ring

theorem defectSign_smul (s : Fin 4 → Bool) (c : R) (P : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (c • P) z m = c * defectSign s P z m := by
  simp only [defectSign, smul_eq_C_mul, map_mul, eval_C]; ring

theorem defectSign_C_mul (s : Fin 4 → Bool) (c : R) (P : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (C c * P) z m = c * defectSign s P z m := by
  simp only [defectSign, map_mul, eval_C]; ring

theorem defectSign_sum {ι : Type*} (s : Fin 4 → Bool) (t : Finset ι)
    (f : ι → MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (∑ a ∈ t, f a) z m = ∑ a ∈ t, defectSign s (f a) z m := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => simp [Finset.sum_insert ha, defectSign_add, ih]

theorem defectSign_map {S : Type*} [CommRing S] (φ : R →+* S) (s : Fin 4 → Bool)
    (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (MvPolynomial.map φ P) (fun v ↦ φ (z v)) m = φ (defectSign s P z m) := by
  simp only [defectSign, map_add, map_sub, map_mul, signVal_map]
  have hL (j : Fin 5) :
      eval (linLowerS s (fun v ↦ φ (z v)) j) (MvPolynomial.map φ P) = φ (eval (linLowerS s z j) P) := by
    have hfun : linLowerS s (fun v ↦ φ (z v)) j = fun v ↦ φ (linLowerS s z j v) :=
      funext fun v ↦ (linLowerS_map φ s z j v).symm
    rw [hfun, eval_map_comp]
  have hU (j : Fin 5) :
      eval (linUpperS s (fun v ↦ φ (z v)) j) (MvPolynomial.map φ P) = φ (eval (linUpperS s z j) P) := by
    have hfun : linUpperS s (fun v ↦ φ (z v)) j = fun v ↦ φ (linUpperS s z j v) :=
      funext fun v ↦ (linUpperS_map φ s z j v).symm
    rw [hfun, eval_map_comp]
  rw [hL m.castSucc, hL m.succ, hU m.castSucc, hU m.succ]

/-! ## Translation lowering, antipodal invariance, and reversal invariance -/

private theorem eval_poly_shift_s {σ R : Type*} [CommRing R] (x : σ → R) (t : R)
    (F : MvPolynomial σ R) :
    Polynomial.eval t (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F) =
      eval (fun v ↦ x v + t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [eval₂_add, map_add, ihp, ihq]
  | mul_X p v ihp => simp [eval₂_mul, map_mul, ihp]

private theorem coeff_zero_poly_shift_s {σ R : Type*} [CommRing R] (x : σ → R)
    (F : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F).coeff 0 = eval x F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_poly_shift_s]; simp

private theorem coeff_one_poly_shift_s {σ R : Type*} [Fintype σ] [CommRing R] (x : σ → R)
    (F : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F).coeff 1 =
      eval x (∑ v : σ, pderiv v F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    rw [eval₂_add, Polynomial.coeff_add, ihp, ihq]
    simp only [map_add, Finset.sum_add_distrib]
  | mul_X p v ihp =>
    rw [eval₂_mul, eval₂_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X, coeff_zero_poly_shift_s, ihp]
    have hpd : ∑ u : σ, pderiv u (p * X v) = (∑ u : σ, pderiv u p) * X v + p := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have h1 : ∑ u : σ, (Pi.single u (1 : MvPolynomial σ R) v) = 1 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [h1, mul_one]; ring
    rw [hpd, map_add, map_mul, eval_X]

/-- **Translation lowering for `defectSign s`:** at every mixed sign corner `s`,
`defectSign s F = 0 → defectSign s (∑ v, ∂_v F) = 0`. -/
theorem defectSign_delta_of_zero {K : Type*} [Field K] [Infinite K]
    {s : Fin 4 → Bool} (hm : sMixed s)
    {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign s F z m = 0)
    (z : InitialData 4 K) (m : Fin 4) :
    defectSign s (∑ v : Vertex 4, pderiv v F) z m = 0 := by
  classical
  let poly : Polynomial K :=
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpperS s z m.castSucc v) + Polynomial.X) F -
     eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpperS s z m.succ v) + Polynomial.X) F) +
    Polynomial.C (signVal (s m)) *
      (eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLowerS s z m.castSucc v) + Polynomial.X) F -
       eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLowerS s z m.succ v) + Polynomial.X) F)
  have hvanish : ∀ t : K, Polynomial.eval t poly = 0 := by
    intro t
    simp only [poly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, eval_poly_shift_s]
    have hL (j : Fin 5) : (fun v ↦ linLowerS s z j v + t) = linLowerS s (fun u ↦ z u + t) j := by
      funext v; exact (linSolS_add_const hm z t (Fin.insertNth j false v)).symm
    have hU (j : Fin 5) : (fun v ↦ linUpperS s z j v + t) = linUpperS s (fun u ↦ z u + t) j := by
      funext v; exact (linSolS_add_const hm z t (Fin.insertNth j true v)).symm
    rw [hL m.castSucc, hL m.succ, hU m.castSucc, hU m.succ]
    exact hdef (fun u ↦ z u + t) m
  have hpoly0 : poly = 0 := by
    by_contra hne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset poly.roots.toFinset
    exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hvanish t)))
  have hc1 : poly.coeff 1 = 0 := by rw [hpoly0, Polynomial.coeff_zero]
  simpa only [poly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    coeff_one_poly_shift_s, defectSign] using hc1

/-- **Universal antipodal invariance:** `defectSign s` vanishing is invariant under `anti4V`
at EVERY sign corner `s : Fin 4 → Bool`! -/
theorem defectSign_rename_anti4 (s : Fin 4 → Bool)
    {F : MvPolynomial (Vertex 4) R}
    (hdef : ∀ (z : InitialData 4 R) (m : Fin 4), defectSign s F z m = 0)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (rename anti4V F) z m = 0 := by
  let w : Vertex 5 → R := fun x ↦ linSolS s z (anti5V x)
  let z' : InitialData 4 R := fun v ↦ w v.val
  have hsol : w = linSolS s z' := by
    refine linSolS_unique (fun _ ↦ rfl) (fun j ↦ ?_) ?_
    · have hsum : ∑ v : Vertex 4, signGrad s v * w (Fin.insertNth j false v) =
          sProd s * ∑ v : Vertex 4, signGrad s (anti4V v) * linSolS s z (Fin.insertNth j true (anti4V v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [w, signGrad_anti4V, anti5V_insertNth, Bool.not_false]
        have hp2 := sProd_mul_self (R := R) s
        calc signGrad s v * linSolS s z (Fin.insertNth j true (anti4V v))
            = (sProd s * sProd s) * (signGrad s v * linSolS s z (Fin.insertNth j true (anti4V v))) := by
              rw [hp2, one_mul]
          _ = sProd s * (sProd s * signGrad s v * linSolS s z (Fin.insertNth j true (anti4V v))) := by ring
      rw [hsum, (Fintype.sum_bijective anti4V anti4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSolS_face s z j true), mul_zero]
    · have hsum : ∑ v : Vertex 4, signGrad s v * w (Fin.insertNth 0 true v) =
          sProd s * ∑ v : Vertex 4, signGrad s (anti4V v) * linSolS s z (Fin.insertNth 0 false (anti4V v)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [w, signGrad_anti4V, anti5V_insertNth, Bool.not_true]
        have hp2 := sProd_mul_self (R := R) s
        calc signGrad s v * linSolS s z (Fin.insertNth 0 false (anti4V v))
            = (sProd s * sProd s) * (signGrad s v * linSolS s z (Fin.insertNth 0 false (anti4V v))) := by
              rw [hp2, one_mul]
          _ = sProd s * (sProd s * signGrad s v * linSolS s z (Fin.insertNth 0 false (anti4V v))) := by ring
      rw [hsum, (Fintype.sum_bijective anti4V anti4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSolS_face s z 0 false), mul_zero]
  have hL (j : Fin 5) : linLowerS s z j ∘ anti4V = linUpperS s z' j := by
    funext v
    have h1 : Fin.insertNth j false (anti4V v) = anti5V (Fin.insertNth j true v) := by
      rw [anti5V_insertNth, Bool.not_true]
    simp only [Function.comp_apply, linLowerS, linUpperS, h1]
    exact congrFun hsol (Fin.insertNth j true v)
  have hU (j : Fin 5) : linUpperS s z j ∘ anti4V = linLowerS s z' j := by
    funext v
    have h1 : Fin.insertNth j true (anti4V v) = anti5V (Fin.insertNth j false v) := by
      rw [anti5V_insertNth, Bool.not_false]
    simp only [Function.comp_apply, linLowerS, linUpperS, h1]
    exact congrFun hsol (Fin.insertNth j false v)
  have h := hdef z' m
  have hrm2 : signVal (R := R) (s m) * signVal (s m) = 1 := signVal_mul_self (s m)
  simp only [defectSign, eval_rename, hL, hU] at h ⊢
  linear_combination signVal (s m) * h -
    (eval (linLowerS s z' m.castSucc) F - eval (linLowerS s z' m.succ) F) * hrm2

/-- Reversal invariance of `defectSign s` when `sRev s = s` (orbits `E`, `E'`). -/
theorem defectSign_rename_rev4 {s : Fin 4 → Bool} (hrev : sRev s = s)
    {F : MvPolynomial (Vertex 4) R}
    (hdef : ∀ (z : InitialData 4 R) (m : Fin 4), defectSign s F z m = 0)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign s (rename rev4V F) z m = 0 := by
  let z' : InitialData 4 R := fun v ↦ z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.2⟩
  have hsol : (fun x ↦ linSolS s z (rev5V x)) = linSolS s z' := by
    refine linSolS_unique (fun v ↦ linSolS_initial s z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.2⟩)
      (fun j ↦ ?_) ?_
    · have hsum : ∑ v : Vertex 4, signGrad s v * linSolS s z (rev5V (Fin.insertNth j false v)) =
          ∑ v : Vertex 4, signGrad s (rev4V v) * linSolS s z (Fin.insertNth (Fin.rev j) false (rev4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [signGrad_rev4V, hrev, rev5V_insertNth]
      rw [hsum]
      exact (Fintype.sum_bijective rev4V rev4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSolS_face s z (Fin.rev j) false)
    · have hsum : ∑ v : Vertex 4, signGrad s v * linSolS s z (rev5V (Fin.insertNth 0 true v)) =
          ∑ v : Vertex 4, signGrad s (rev4V v) * linSolS s z (Fin.insertNth (Fin.rev 0) true (rev4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [signGrad_rev4V, hrev, rev5V_insertNth]
      rw [hsum]
      exact (Fintype.sum_bijective rev4V rev4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSolS_face s z (Fin.rev 0) true)
  have hL (j : Fin 5) : linLowerS s z j ∘ rev4V = linLowerS s z' (Fin.rev j) := by
    funext v
    have h1 : Fin.insertNth j false (rev4V v) = rev5V (Fin.insertNth (Fin.rev j) false v) := by
      rw [rev5V_insertNth, Fin.rev_rev]
    simp only [Function.comp_apply, linLowerS, h1]
    exact congrFun hsol (Fin.insertNth (Fin.rev j) false v)
  have hU (j : Fin 5) : linUpperS s z j ∘ rev4V = linUpperS s z' (Fin.rev j) := by
    funext v
    have h1 : Fin.insertNth j true (rev4V v) = rev5V (Fin.insertNth (Fin.rev j) true v) := by
      rw [rev5V_insertNth, Fin.rev_rev]
    simp only [Function.comp_apply, linUpperS, h1]
    exact congrFun hsol (Fin.insertNth (Fin.rev j) true v)
  have hrev_cast : Fin.rev m.castSucc = m.rev.succ := by revert m; decide
  have hrev_succ : Fin.rev m.succ = m.rev.castSucc := by revert m; decide
  have hsm : s m = s m.rev := by
    have := congrFun hrev m; simpa [sRev] using this.symm
  have h := hdef z' m.rev
  simp only [defectSign, eval_rename, hL, hU, hrev_cast, hrev_succ, hsm] at h ⊢
  linear_combination -h

/-! ## Exact ODD-degree sign-twist duality between `s` and `sNeg s` -/

/-- `linSolS (sNeg s) z` is obtained from `linSolS s` by the 5-cube alternating gauge `g5`. -/
theorem linSolS_sNeg (s : Fin 4 → Bool) (z : InitialData 4 R) (x : Vertex 5) :
    linSolS (sNeg s) z x = g5 x * linSolS s (fun v ↦ g5 v.val * z v) x := by
  have h : (fun w ↦ g5 w * linSolS s (fun v ↦ g5 v.val * z v) w) = linSolS (sNeg s) z := by
    refine linSolS_unique (fun v ↦ by rw [linSolS_initial, ← mul_assoc, altSign_sq, one_mul])
      (fun j ↦ ?_) ?_
    · have hsum : ∑ v : Vertex 4, signGrad (sNeg s) v *
            (g5 (Fin.insertNth j false v) * linSolS s (fun u ↦ g5 u.val * z u) (Fin.insertNth j false v)) =
          ∑ v : Vertex 4, signGrad s v * linSolS s (fun u ↦ g5 u.val * z u) (Fin.insertNth j false v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [signGrad_sNeg, g5_insertNth_false]
        have hg2 : g4 (R := R) v * g4 v = 1 := altSign_sq v
        linear_combination signGrad s v * linSolS s (fun u ↦ g5 u.val * z u) (Fin.insertNth j false v) * hg2
      rw [hsum, linSolS_face]
    · have hsum : ∑ v : Vertex 4, signGrad (sNeg s) v *
            (g5 (Fin.insertNth 0 true v) * linSolS s (fun u ↦ g5 u.val * z u) (Fin.insertNth 0 true v)) =
          -∑ v : Vertex 4, signGrad s v * linSolS s (fun u ↦ g5 u.val * z u) (Fin.insertNth 0 true v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [signGrad_sNeg, g5_insertNth_true]
        have hg2 : g4 (R := R) v * g4 v = 1 := altSign_sq v
        linear_combination -(signGrad s v * linSolS s (fun u ↦ g5 u.val * z u) (Fin.insertNth 0 true v) * hg2)
      rw [hsum, linSolS_face, neg_zero]
  exact (congrFun h x).symm

/-- For EVERY odd degree `d`, `defectSign (sNeg s) F z m = -defectSign s (signTwist F) y m`. -/
theorem defectSign_sNeg_of_odd (s : Fin 4 → Bool) {d : ℕ} (hodd : Odd d)
    {F : MvPolynomial (Vertex 4) R} (hF : homogSqPart d F = F)
    (z : InitialData 4 R) (m : Fin 4) :
    defectSign (sNeg s) F z m =
      -defectSign s (signTwist F) (fun v ↦ g5 v.val * z v) m := by
  have hL (j : Fin 5) :
      eval (linLowerS (sNeg s) z j) F =
        eval (linLowerS s (fun v ↦ g5 v.val * z v) j) (signTwist F) := by
    rw [eval_signTwist]
    have hfun : linLowerS (sNeg s) z j =
        fun v ↦ g4 v * linLowerS s (fun u ↦ g5 u.val * z u) j v := by
      funext v; simp [linLowerS, linSolS_sNeg, g5_insertNth_false]
    rw [hfun]
  have hU (i : Fin 5) :
      eval (linUpperS (sNeg s) z i) F =
        -eval (linUpperS s (fun v ↦ g5 v.val * z v) i) (signTwist F) := by
    have hst : homogSqPart d (signTwist F) = signTwist F := by
      rw [← signTwist_homogSqPart, hF]
    have hneg := eval_neg_homogSqPart d (signTwist F) (linUpperS s (fun v ↦ g5 v.val * z v) i)
    rw [hst, hodd.neg_one_pow, neg_one_mul] at hneg
    rw [← hneg, eval_signTwist]
    have hfun : linUpperS (sNeg s) z i =
        fun v ↦ g4 v * -linUpperS s (fun u ↦ g5 u.val * z u) i v := by
      funext v; simp [linUpperS, linSolS_sNeg, g5_insertNth_true]
    rw [hfun]
  unfold defectSign
  rw [hL m.castSucc, hL m.succ, hU m.castSucc, hU m.succ]
  simp only [sNeg, signVal_not]
  ring

private theorem twist_init_invol_s (y : InitialData 4 R) :
    (fun v : InitialVertex 4 ↦ g5 v.val * (g5 v.val * y v)) = y := by
  funext v; rw [← mul_assoc, altSign_sq, one_mul]

/-- Transport degree-3 kernel from `s` to `sNeg s` with ZERO extra certificates! -/
theorem ker_defectSign_sNeg_deg3 {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool)
    (hker_s : ∀ C3 : MvPolynomial (Vertex 4) K, homogSqPart 3 C3 = C3 →
      (∀ z m, defectSign s C3 z m = 0) → ∃ κ : K, C3 = C κ * elemSymSign s 3)
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign (sNeg s) C3 z m = 0) :
    ∃ κ : K, C3 = C κ * elemSymSign (sNeg s) 3 := by
  have hst : homogSqPart 3 (signTwist C3) = signTwist C3 := by
    rw [← signTwist_homogSqPart, hC3]
  have hdef' : ∀ (y : InitialData 4 K) (m : Fin 4), defectSign s (signTwist C3) y m = 0 := by
    intro y m
    have h := hdef (fun v ↦ g5 v.val * y v) m
    rw [defectSign_sNeg_of_odd s ⟨1, rfl⟩ hC3, twist_init_invol_s] at h
    exact neg_eq_zero.mp h
  obtain ⟨κ, hκ⟩ := hker_s (signTwist C3) hst hdef'
  refine ⟨κ, ?_⟩
  apply signTwist_injective
  rw [map_mul, signTwist_C, signTwist_elemSymSign, sNeg_sNeg]
  exact hκ

/-- Transport injectivity of `defectSign` at ANY odd degree `d` from `s` to `sNeg s` with ZERO
extra certificates! -/
theorem defectSign_sNeg_injective_of_odd {K : Type*} [Field K] [CharZero K]
    (s : Fin 4 → Bool) {d : ℕ} (hodd : Odd d)
    (hinj_s : ∀ F : MvPolynomial (Vertex 4) K, homogSqPart d F = F →
      (∀ z m, defectSign s F z m = 0) → F = 0)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (m : Fin 4), defectSign (sNeg s) F z m = 0) :
    F = 0 := by
  have hst : homogSqPart d (signTwist F) = signTwist F := by
    rw [← signTwist_homogSqPart, hF]
  have hdef' : ∀ (y : InitialData 4 K) (m : Fin 4), defectSign s (signTwist F) y m = 0 := by
    intro y m
    have h := hdef (fun v ↦ g5 v.val * y v) m
    rw [defectSign_sNeg_of_odd s hodd hF, twist_init_invol_s] at h
    exact neg_eq_zero.mp h
  have h0 := hinj_s (signTwist F) hst hdef'
  exact signTwist_injective (by rw [h0, map_zero])

end SignLinear

end IntegrableSystems.BHCC.SignCornersAllDeg
