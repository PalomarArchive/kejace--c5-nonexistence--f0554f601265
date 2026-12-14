module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Upper
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Lower0
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Lower1
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Lower2
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Lower3
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Lower4
public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Output39

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

theorem jet39_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 39 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const_quotient (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet39 packet39_zero
    (by
      intro i
      fin_cases i
      · simpa [φ] using packet39Lower0_quotient c
      · simpa [φ] using packet39Lower1_quotient c
      · simpa [φ] using packet39Lower2_quotient c
      · simpa [φ] using packet39Lower3_quotient c
      · simpa [φ] using packet39Lower4_quotient c
    ) (by simpa [φ] using packet39Upper_quotient c) 2 true
  have he := coeff_eq_of_φ_eq (packet39Output39_quotient c) 3 le_rfl
  simp only [List.getD_cons_succ, List.getD_cons_zero] at he
  exact he.symm.trans h

end IntegrableSystems.BHCC.AllMinusQuadrics
