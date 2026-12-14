module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Data
public import IntegrableSystems.BHCC.ChunkedJetCertificate

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet39Lower4Parts : List (Family (Vertex 4) × TS) :=
  [((family.drop 0).take 16, [[], [], [], []]),
   ((family.drop 16).take 16, [[], [], [], []]),
   ((family.drop 32).take 16, [[], [], [], []]),
   ((family.drop 48).take 16, [[], [], [], []]),
   ((family.drop 64).take 16, [[], [], [], []]),
   ((family.drop 80).take 16, [[], [], [], []]),
   ((family.drop 96).take 16, [[], [], [], []]),
   ((family.drop 112).take 16, [[], [], [], []]),
   ((family.drop 128).take 16, [[], [], [], []])]

theorem packet39Lower4_check0 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨0, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨0, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check1 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨1, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨1, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check2 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨2, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨2, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check3 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨3, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨3, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check4 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨4, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨4, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check5 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨5, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨5, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check6 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨6, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨6, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check7 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨7, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨7, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_check8 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get ⟨8, by decide⟩).1).getD k [])
    ((packet39Lower4Parts.get ⟨8, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower4_terms : chunkTerms packet39Lower4Parts = family := by
  decide +kernel

theorem packet39Lower4_sum : ∀ k : Fin 4, pbeq
    ((chunkResult packet39Lower4Parts).getD k [])
    (([] : TS).getD k []) = true := by
  decide +kernel

theorem packet39Lower4_quotient {K : Type*} [CommRing K] (c : ℕ → K) :
    φ 3 c (seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) family) = φ 3 c [] := by
  have checks (j : Fin 9) :
      φ 3 c (seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 4 false v)) (packet39Lower4Parts.get j).1) =
        φ 3 c (packet39Lower4Parts.get j).2 := by
    fin_cases j
    · exact φ_eq_of_checks packet39Lower4_check0 c
    · exact φ_eq_of_checks packet39Lower4_check1 c
    · exact φ_eq_of_checks packet39Lower4_check2 c
    · exact φ_eq_of_checks packet39Lower4_check3 c
    · exact φ_eq_of_checks packet39Lower4_check4 c
    · exact φ_eq_of_checks packet39Lower4_check5 c
    · exact φ_eq_of_checks packet39Lower4_check6 c
    · exact φ_eq_of_checks packet39Lower4_check7 c
    · exact φ_eq_of_checks packet39Lower4_check8 c
  have he := φ_seriesOf_chunks 3 c (fun v ↦ packet39 (Fin.insertNth 4 false v)) packet39Lower4Parts
    (List.forall_mem_iff_get.mpr checks)
  rw [packet39Lower4_terms] at he
  exact he.trans (φ_eq_of_checks packet39Lower4_sum c)

end IntegrableSystems.BHCC.AllMinusQuadrics
