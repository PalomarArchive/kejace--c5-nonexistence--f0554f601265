module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init0
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init1
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init2
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init3
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init4
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init5
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init6
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Init7
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step0
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step1
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step2
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step3
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step4
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step5
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step6
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step7
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step8
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step9
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step10
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step11
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step12
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step13
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step14
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step15
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step16
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step17
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step18
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step19
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step20
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step21
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step22
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step23
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step24
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step25
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step26
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Step27
public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Tri

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

private def allInitChunks : List (List (ℕ × Fin 4 × Fin 26 × Fin 26 × Fin 26)) := [initChunk0, initChunk1, initChunk2, initChunk3, initChunk4, initChunk5, initChunk6, initChunk7]
private def allStepChunks : List (List BankStep) := [stepChunk0, stepChunk1, stepChunk2, stepChunk3, stepChunk4, stepChunk5, stepChunk6, stepChunk7, stepChunk8, stepChunk9, stepChunk10, stepChunk11, stepChunk12, stepChunk13, stepChunk14, stepChunk15, stepChunk16, stepChunk17, stepChunk18, stepChunk19, stepChunk20, stepChunk21, stepChunk22, stepChunk23, stepChunk24, stepChunk25, stepChunk26, stepChunk27]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
private theorem cov_ok : checkCoverage 604 7399 allInitChunks allStepChunks = true := by
  decide +kernel

theorem chart0_deg3_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0)
    (hne1 : r 0 ≠ 1) (hneneg1 : r 0 ≠ -1)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (h2 : homogSqPart 2 P = 0) :
    homogSqPart 3 P = 0 := by
  refine torus_deg3_chart_eq_zero 0 hr hne1 hneneg1 hP hc h0 hg h2 cov_ok ?_ ?_ tri_ok ?_
  · unfold allInitChunks
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact init0_ok
    · exact init1_ok
    · exact init2_ok
    · exact init3_ok
    · exact init4_ok
    · exact init5_ok
    · exact init6_ok
    · exact init7_ok
  · unfold allStepChunks
    intro ch hch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact step0_ok
    · exact step1_ok
    · exact step2_ok
    · exact step3_ok
    · exact step4_ok
    · exact step5_ok
    · exact step6_ok
    · exact step7_ok
    · exact step8_ok
    · exact step9_ok
    · exact step10_ok
    · exact step11_ok
    · exact step12_ok
    · exact step13_ok
    · exact step14_ok
    · exact step15_ok
    · exact step16_ok
    · exact step17_ok
    · exact step18_ok
    · exact step19_ok
    · exact step20_ok
    · exact step21_ok
    · exact step22_ok
    · exact step23_ok
    · exact step24_ok
    · exact step25_ok
    · exact step26_ok
    · exact step27_ok
  · intro e he
    exact of_decide_eq_true ((List.all_eq_true.mp bound_ok) e he)

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
