module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet00
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet01
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet02
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet03
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet04
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet05
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet06
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet07
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet08
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet09
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet10
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet11
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet12
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet13
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet14
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet15
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet16
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet17
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet18
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet19
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet20
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet21
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet22
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet23
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet24
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet25
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet26
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet27
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet28
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet29
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet30
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet31
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet32
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet33
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet34
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet35
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet36
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet37
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet38
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet40
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet41
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet42
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet43
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet44
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet45
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet46
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet47
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet48
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet49
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet50
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet51
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet52
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet53
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet54
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet55
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet56
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet57
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet58
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet59
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet60
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet61
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet62
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet63
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet64
public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators
public import IntegrableSystems.BHCC.AllMinusQuadrics.Squares
public import IntegrableSystems.BHCC.AllMinusQuadrics.Affine

/-! Kernel-checked exclusion of the explicit eleven-parameter all-minus family.
The separate statement that every all-minus quadratic Hessian lies in this family
is not asserted here. -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.TropicalCross

variable {K : Type*} [Field K] [CharZero K]

theorem all_generators_eq_zero (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    ∀ g ∈ generators, FPoly.eval g c = 0 := by
  have hall : ∀ j : Fin 66, FPoly.eval (generators.getD j.val []) c = 0 := by
    intro j
    fin_cases j
    · exact jet0_eq_zero c hc
    · exact jet1_eq_zero c hc
    · exact jet2_eq_zero c hc
    · exact jet3_eq_zero c hc
    · exact jet4_eq_zero c hc
    · exact jet5_eq_zero c hc
    · exact jet6_eq_zero c hc
    · exact jet7_eq_zero c hc
    · exact jet8_eq_zero c hc
    · exact jet9_eq_zero c hc
    · exact jet10_eq_zero c hc
    · exact jet11_eq_zero c hc
    · exact jet12_eq_zero c hc
    · exact jet13_eq_zero c hc
    · exact jet14_eq_zero c hc
    · exact jet15_eq_zero c hc
    · exact jet16_eq_zero c hc
    · exact jet17_eq_zero c hc
    · exact jet18_eq_zero c hc
    · exact jet19_eq_zero c hc
    · exact jet20_eq_zero c hc
    · exact jet21_eq_zero c hc
    · exact jet22_eq_zero c hc
    · exact jet23_eq_zero c hc
    · exact jet24_eq_zero c hc
    · exact jet25_eq_zero c hc
    · exact jet26_eq_zero c hc
    · exact jet27_eq_zero c hc
    · exact jet28_eq_zero c hc
    · exact jet29_eq_zero c hc
    · exact jet30_eq_zero c hc
    · exact jet31_eq_zero c hc
    · exact jet32_eq_zero c hc
    · exact jet33_eq_zero c hc
    · exact jet34_eq_zero c hc
    · exact jet35_eq_zero c hc
    · exact jet36_eq_zero c hc
    · exact jet37_eq_zero c hc
    · exact jet38_eq_zero c hc
    · exact jet39_eq_zero c hc
    · exact jet40_eq_zero c hc
    · exact jet41_eq_zero c hc
    · exact jet42_eq_zero c hc
    · exact jet43_eq_zero c hc
    · exact jet44_eq_zero c hc
    · exact jet45_eq_zero c hc
    · exact jet46_eq_zero c hc
    · exact jet47_eq_zero c hc
    · exact jet48_eq_zero c hc
    · exact jet49_eq_zero c hc
    · exact jet50_eq_zero c hc
    · exact jet51_eq_zero c hc
    · exact jet52_eq_zero c hc
    · exact jet53_eq_zero c hc
    · exact jet54_eq_zero c hc
    · exact jet55_eq_zero c hc
    · exact jet56_eq_zero c hc
    · exact jet57_eq_zero c hc
    · exact jet58_eq_zero c hc
    · exact jet59_eq_zero c hc
    · exact jet60_eq_zero c hc
    · exact jet61_eq_zero c hc
    · exact jet62_eq_zero c hc
    · exact jet63_eq_zero c hc
    · exact jet64_eq_zero c hc
    · exact jet65_eq_zero c hc
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have hj66 : j < 66 := hj
  have he := hall ⟨j, hj66⟩
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    Option.getD_some] using he

theorem parameters_eq_zero_of_consistent (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) : ∀ j, j < 11 → c j = 0 := by
  have hg : ∀ g ∈ packedGenerators, FPoly.eval g c = 0 := by
    rw [packedGenerators_eq]
    exact all_generators_eq_zero c hc
  have h : ∀ j : Fin 11, c j.val = 0 := by
    intro j
    fin_cases j
    · exact parameter0_eq_zero c hg
    · exact parameter1_eq_zero c hg
    · exact parameter2_eq_zero c hg
    · exact parameter3_eq_zero c hg
    · exact parameter4_eq_zero c hg
    · exact parameter5_eq_zero c hg
    · exact parameter6_eq_zero c hg
    · exact parameter7_eq_zero c hg
    · exact parameter8_eq_zero c hg
    · exact parameter9_eq_zero c hg
    · exact parameter10_eq_zero c hg
  intro j hj
  exact h ⟨j, hj⟩

theorem not_isBHCCPoly (c : ℕ → K) : ¬ IsBHCCPoly (polyOf c family) := by
  intro hb
  obtain ⟨A, _, hc, _, _⟩ := hb.2
  exact not_isBHCCPoly_of_parameters_zero c (parameters_eq_zero_of_consistent c hc) hb

end IntegrableSystems.BHCC.AllMinusQuadrics
