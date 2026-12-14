module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0OffCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01CaseIIb
public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly

/-!
# Unconditional Closure of `O1SingCell0` (`Sing {0}`)

Combines:
1. Unconditional Theorem N01 (`Sing0N01.not_van01`), excluding `VAN(01)` at any generic layered
   point with `g₀ ≠ 0`;
2. Universal 14-column `Sing {0}` closure (`Sing0OffCore.sing0_all_false_of_not_van01`), closing
   all `Sing {0}` orbits (both core and off-core, without even invoking `CertOne0Locus`)!

Together these unconditionally prove **`theorem o1SingCell0_uncond : O1SingCell0 K`** over any
algebraically closed field of characteristic zero.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Close

open MvPolynomial
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0OffCore
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

/-- **Unconditional exclusion of all `Sing {0}` orbits (`SingData Q` + `SingW3SuppEq Q {0}`).** -/
theorem false_of_singData_w3SuppEq_0 {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0}) : False := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hα4_ne : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun h0 ↦
    h.hα (rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := by
    intro h0
    have h1 : pderiv (0 : Fin 4) (allDegA Q) = rename Fin.succ (allDegAlpha Q) := by
      unfold allDegA
      rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
      have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [map_add, hp, hq, add_zero]
        | mul_X p i ih =>
          simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
            Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
      rw [hr, hr]; ring
    rw [h0, map_zero] at h1
    exact hα4_ne h1.symm
  have hcg0_ne : clearedGradX Q (lagW3 0) ≠ 0 := (hT 0).mpr (by simp)
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha Q) * allDegA Q * clearedGradX Q (lagW3 0)
  have hP_ne : P_nz ≠ 0 := mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hcg0_ne
  obtain ⟨x, hx⟩ := exists_eval_ne_zero_of_ne_zero hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hcg0x⟩ := hx
  have hgrad0 : eval (splitProfX Q x) (pderiv (lagW3 0) Q) ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 0) x hαx] at hcg0x
    exact right_ne_zero_of_mul hcg0x
  have hg0 : normG Q x 0 ≠ 0 := by
    unfold normG; exact div_ne_zero (neg_ne_zero.mpr hgrad0) hAx
  have hg_zero (q : Fin 4) (hq : q ≠ 0) : normG Q x q = 0 := by
    have hcgq : clearedGradX Q (lagW3 q) = 0 := by
      by_contra hne
      have hmem : q ∈ ({0} : Finset (Fin 4)) := (hT q).mp hne
      exact hq (Finset.mem_singleton.mp hmem)
    have hev := eval_clearedGradX Q (lagW3 q) x hαx
    rw [hcgq, map_zero] at hev
    have hpd0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)
    simp [normG, hpd0]
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact Nat.one_ne_zero
  have hA0 := hatA_ne_zero hcan.multiAffine hcan.irreducible ht (0 : Fin 5)
  obtain ⟨N, D, G, -, -, hfacA, hfacB⟩ :=
    cleared_reduced hcan.multiAffine hcan.consistent hA0
  have hnotvan := not_van01 hcan.multiAffine hcan.irreducible h.hQ.degreeOf_eq_one h.hΔ
    hαx hAx hg0 (by rw [hg_zero 1 (by decide), add_zero]; exact hg0) hfacA hfacB
  exact sing0_all_false_of_not_van01 h hαx hAx hg0
    (hg_zero 1 (by decide)) (hg_zero 2 (by decide)) (hg_zero 3 (by decide))
    N D G hfacA hfacB hnotvan

/-- **Unconditional closure of `O1SingCell0` (`Sing {0}`).** -/
theorem o1SingCell0_uncond {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    O1SingCell0 K :=
  fun _ h hT _ ↦ false_of_singData_w3SuppEq_0 h hT

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Close
