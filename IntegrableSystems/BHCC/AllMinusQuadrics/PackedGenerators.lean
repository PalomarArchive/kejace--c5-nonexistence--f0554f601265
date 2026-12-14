module

public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators00
public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators01
public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators02
public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators03
public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators04
public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGenerators05

@[expose] public section


namespace IntegrableSystems.BHCC.AllMinusQuadrics

open CubeType.JetCert CubeType.TropicalCross

theorem packedGenerators_eq : packedGenerators = generators := by
  have hall : ∀ j : Fin 66, packedGenerators.getD j.val [] = generators.getD j.val [] := by
    intro j
    fin_cases j
    · exact packedGenerator0_eq
    · exact packedGenerator1_eq
    · exact packedGenerator2_eq
    · exact packedGenerator3_eq
    · exact packedGenerator4_eq
    · exact packedGenerator5_eq
    · exact packedGenerator6_eq
    · exact packedGenerator7_eq
    · exact packedGenerator8_eq
    · exact packedGenerator9_eq
    · exact packedGenerator10_eq
    · exact packedGenerator11_eq
    · exact packedGenerator12_eq
    · exact packedGenerator13_eq
    · exact packedGenerator14_eq
    · exact packedGenerator15_eq
    · exact packedGenerator16_eq
    · exact packedGenerator17_eq
    · exact packedGenerator18_eq
    · exact packedGenerator19_eq
    · exact packedGenerator20_eq
    · exact packedGenerator21_eq
    · exact packedGenerator22_eq
    · exact packedGenerator23_eq
    · exact packedGenerator24_eq
    · exact packedGenerator25_eq
    · exact packedGenerator26_eq
    · exact packedGenerator27_eq
    · exact packedGenerator28_eq
    · exact packedGenerator29_eq
    · exact packedGenerator30_eq
    · exact packedGenerator31_eq
    · exact packedGenerator32_eq
    · exact packedGenerator33_eq
    · exact packedGenerator34_eq
    · exact packedGenerator35_eq
    · exact packedGenerator36_eq
    · exact packedGenerator37_eq
    · exact packedGenerator38_eq
    · exact packedGenerator39_eq
    · exact packedGenerator40_eq
    · exact packedGenerator41_eq
    · exact packedGenerator42_eq
    · exact packedGenerator43_eq
    · exact packedGenerator44_eq
    · exact packedGenerator45_eq
    · exact packedGenerator46_eq
    · exact packedGenerator47_eq
    · exact packedGenerator48_eq
    · exact packedGenerator49_eq
    · exact packedGenerator50_eq
    · exact packedGenerator51_eq
    · exact packedGenerator52_eq
    · exact packedGenerator53_eq
    · exact packedGenerator54_eq
    · exact packedGenerator55_eq
    · exact packedGenerator56_eq
    · exact packedGenerator57_eq
    · exact packedGenerator58_eq
    · exact packedGenerator59_eq
    · exact packedGenerator60_eq
    · exact packedGenerator61_eq
    · exact packedGenerator62_eq
    · exact packedGenerator63_eq
    · exact packedGenerator64_eq
    · exact packedGenerator65_eq
  apply List.ext_getElem (by decide +kernel)
  intro j hj hk
  have hj66 : j < 66 := hj
  have h := hall ⟨j, hj66⟩
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem hk, Option.getD_some] using h

end IntegrableSystems.BHCC.AllMinusQuadrics
