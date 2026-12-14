module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Data
public import IntegrableSystems.BHCC.ChunkedJetCertificate

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet39UpperParts : List (Family (Vertex 4) × TS) :=
  [((family.drop 0).take 16, [[], [], parsePoly "-2 5 1;-1 6 1;-4 7 1;-2 8 1;-8 9 1;-4 10 1", parsePoly "-10 4 1 5 1;-6 4 1 6 1;-22 4 1 7 1;-10 4 1 8 1;-36 4 1 9 1;-22 4 1 10 1;-7 5 2;-10 5 1 6 1;-13 5 1 7 1;7 5 1 8 1;-2 5 1 9 1;11 5 1 10 1;-4 6 2;-13 6 1 7 1;2 6 1 8 1;-6 6 1 9 1;-1 6 1 10 1;4 7 2;32 7 1 8 1;60 7 1 9 1;56 7 1 10 1;14 8 2;76 8 1 9 1;56 8 1 10 1;88 9 2;156 9 1 10 1;52 10 2"]),
   ((family.drop 16).take 16, [[], [], [], []]),
   ((family.drop 32).take 16, [[], [], [], []]),
   ((family.drop 48).take 16, [[], [], [], []]),
   ((family.drop 64).take 16, [[], [], [], []]),
   ((family.drop 80).take 16, [[], [], [], []]),
   ((family.drop 96).take 16, [[], [], [], []]),
   ((family.drop 112).take 16, [[], [], parsePoly "2 5 1", parsePoly "10 4 1 5 1;7 5 2;6 5 1 6 1;-14 5 1 8 1;-20 5 1 9 1;-24 5 1 10 1"]),
   ((family.drop 128).take 16, [[], [], parsePoly "1 6 1;4 7 1;2 8 1;8 9 1;4 10 1", parsePoly "6 4 1 6 1;22 4 1 7 1;10 4 1 8 1;36 4 1 9 1;22 4 1 10 1;4 5 1 6 1;13 5 1 7 1;7 5 1 8 1;22 5 1 9 1;13 5 1 10 1;4 6 2;13 6 1 7 1;-2 6 1 8 1;6 6 1 9 1;1 6 1 10 1;-4 7 2;-32 7 1 8 1;-60 7 1 9 1;-56 7 1 10 1;-14 8 2;-76 8 1 9 1;-56 8 1 10 1;-88 9 2;-156 9 1 10 1;-52 10 2"])]

theorem packet39Upper_check0 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨0, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨0, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check1 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨1, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨1, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check2 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨2, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨2, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check3 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨3, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨3, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check4 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨4, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨4, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check5 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨5, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨5, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check6 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨6, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨6, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check7 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨7, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨7, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_check8 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get ⟨8, by decide⟩).1).getD k [])
    ((packet39UpperParts.get ⟨8, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Upper_terms : chunkTerms packet39UpperParts = family := by
  decide +kernel

theorem packet39Upper_sum : ∀ k : Fin 4, pbeq
    ((chunkResult packet39UpperParts).getD k [])
    (([] : TS).getD k []) = true := by
  decide +kernel

theorem packet39Upper_quotient {K : Type*} [CommRing K] (c : ℕ → K) :
    φ 3 c (seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) family) = φ 3 c [] := by
  have checks (j : Fin 9) :
      φ 3 c (seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 true v)) (packet39UpperParts.get j).1) =
        φ 3 c (packet39UpperParts.get j).2 := by
    fin_cases j
    · exact φ_eq_of_checks packet39Upper_check0 c
    · exact φ_eq_of_checks packet39Upper_check1 c
    · exact φ_eq_of_checks packet39Upper_check2 c
    · exact φ_eq_of_checks packet39Upper_check3 c
    · exact φ_eq_of_checks packet39Upper_check4 c
    · exact φ_eq_of_checks packet39Upper_check5 c
    · exact φ_eq_of_checks packet39Upper_check6 c
    · exact φ_eq_of_checks packet39Upper_check7 c
    · exact φ_eq_of_checks packet39Upper_check8 c
  have he := φ_seriesOf_chunks 3 c (fun v ↦ packet39 (Fin.insertNth 0 true v)) packet39UpperParts
    (List.forall_mem_iff_get.mpr checks)
  rw [packet39Upper_terms] at he
  exact he.trans (φ_eq_of_checks packet39Upper_sum c)

end IntegrableSystems.BHCC.AllMinusQuadrics
