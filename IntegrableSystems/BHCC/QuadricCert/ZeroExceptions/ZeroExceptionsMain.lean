module

public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.CornersA
public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.CornersB
public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.CornersC
public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.CornersD
public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.LineLeft
public import IntegrableSystems.BHCC.QuadricCert.ZeroExceptions.LineRight

/-!
# Zero-gradient exceptional lines and `{0, -1}` corners exclusion for O1 quadrics

Combines the 14 `{0, -1}` corner certificates (`CornersA`–`CornersD`), the two `t = 1`
line-point certificates, and the two uniform exceptional-line certificates (`LineLeft`,
`LineRight`) to prove `exceptional_lines_false` and `zero_minus_corners_false`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroExceptions

open IntegrableSystems.BHCC.QuadricCert

theorem exceptional_lines_false {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hline : (r 0 = 0 ∧ r 1 = -1 ∧ r 3 = -1 ∧ r 2 ≠ 0 ∧ r 2 ≠ -1) ∨
             (r 0 = -1 ∧ r 2 = -1 ∧ r 3 = 0 ∧ r 1 ≠ 0 ∧ r 1 ≠ -1))
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars) :
    False := by
  rcases hline with ⟨hr0, hr1, hr3, ht0, htm1⟩ | ⟨hr0, hr2, hr3, ht0, htm1⟩
  · by_cases ht1 : r 2 = 1
    · exact plus_left_false ⟨hr0, hr1, ht1, hr3⟩ hc hirr hsupp
    · exact line_left_false ⟨hr0, hr1, hr3⟩ ht0 ht1 htm1 hc hirr hsupp
  · by_cases ht1 : r 1 = 1
    · exact plus_right_false ⟨hr0, ht1, hr2, hr3⟩ hc hirr hsupp
    · exact line_right_false ⟨hr0, hr2, hr3⟩ ht0 ht1 htm1 hc hirr hsupp

theorem zero_minus_corners_false {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hhasZero : ∃ i : Fin 4, r i = 0)
    (hhasNonZero : ∃ i : Fin 4, r i ≠ 0)
    (hcorner : ∀ i : Fin 4, r i = 0 ∨ r i = -1)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars) :
    False := by
  rcases hcorner 0 with h0 | h0 <;>
  rcases hcorner 1 with h1 | h1 <;>
  rcases hcorner 2 with h2 | h2 <;>
  rcases hcorner 3 with h3 | h3
  · obtain ⟨i, hi⟩ := hhasNonZero
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
    · exact hi h3
  · exact corner_zzzm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_zzmz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_zzmm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_zmzz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_zmzm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_zmmz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_zmmm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mzzz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mzzm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mzmz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mzmm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mmzz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mmzm_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · exact corner_mmmz_false ⟨h0, h1, h2, h3⟩ hc hirr hsupp
  · obtain ⟨i, hi⟩ := hhasZero
    have hm1 : (-1 : K) ≠ 0 := by norm_num
    fin_cases i
    · exact hm1 (h0.symm.trans hi)
    · exact hm1 (h1.symm.trans hi)
    · exact hm1 (h2.symm.trans hi)
    · exact hm1 (h3.symm.trans hi)

end IntegrableSystems.BHCC.QuadricCert.ZeroExceptions
