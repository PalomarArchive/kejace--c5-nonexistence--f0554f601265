module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Packet39Data
public import IntegrableSystems.BHCC.ChunkedJetCertificate

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet39Lower0Parts : List (Family (Vertex 4) × TS) :=
  [((family.drop 0).take 16, [[], [], parsePoly "4 4 1;2 5 1;3 6 1;-6 8 1;-12 9 1;-8 10 1", parsePoly "12 4 2;14 4 1 5 1;17 4 1 6 1;-34 4 1 8 1;-64 4 1 9 1;-48 4 1 10 1;4 5 2;10 5 1 6 1;-20 5 1 8 1;-38 5 1 9 1;-28 5 1 10 1;6 6 2;-24 6 1 8 1;-45 6 1 9 1;-34 6 1 10 1;24 8 2;90 8 1 9 1;68 8 1 10 1;84 9 2;128 9 1 10 1;48 10 2"]),
   ((family.drop 16).take 16, [[], [], [], []]),
   ((family.drop 32).take 16, [[], [], [], []]),
   ((family.drop 48).take 16, [[], [], [], []]),
   ((family.drop 64).take 16, [[], [], [], []]),
   ((family.drop 80).take 16, [[], [], [], []]),
   ((family.drop 96).take 16, [[], [], [], []]),
   ((family.drop 112).take 16, [[], [], parsePoly "-4 4 1;-2 5 1;-3 6 1;6 8 1;10 9 1;8 10 1", parsePoly "-12 4 2;-14 4 1 5 1;-17 4 1 6 1;34 4 1 8 1;60 4 1 9 1;48 4 1 10 1;-4 5 2;-10 5 1 6 1;20 5 1 8 1;36 5 1 9 1;28 5 1 10 1;-6 6 2;24 6 1 8 1;42 6 1 9 1;34 6 1 10 1;-24 8 2;-84 8 1 9 1;-68 8 1 10 1;-72 9 2;-120 9 1 10 1;-48 10 2"]),
   ((family.drop 128).take 16, [[], [], parsePoly "2 9 1", parsePoly "4 4 1 9 1;2 5 1 9 1;3 6 1 9 1;-6 8 1 9 1;-12 9 2;-8 9 1 10 1"])]

theorem packet39Lower0_check0 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨0, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨0, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check1 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨1, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨1, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check2 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨2, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨2, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check3 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨3, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨3, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check4 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨4, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨4, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check5 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨5, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨5, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check6 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨6, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨6, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check7 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨7, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨7, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_check8 : ∀ k : Fin 4, pbeq
    ((seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get ⟨8, by decide⟩).1).getD k [])
    ((packet39Lower0Parts.get ⟨8, by decide⟩).2.getD k []) = true := by
  decide +kernel

theorem packet39Lower0_terms : chunkTerms packet39Lower0Parts = family := by
  decide +kernel

theorem packet39Lower0_sum : ∀ k : Fin 4, pbeq
    ((chunkResult packet39Lower0Parts).getD k [])
    (([] : TS).getD k []) = true := by
  decide +kernel

theorem packet39Lower0_quotient {K : Type*} [CommRing K] (c : ℕ → K) :
    φ 3 c (seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) family) = φ 3 c [] := by
  have checks (j : Fin 9) :
      φ 3 c (seriesOf 3 (fun v ↦ packet39 (Fin.insertNth 0 false v)) (packet39Lower0Parts.get j).1) =
        φ 3 c (packet39Lower0Parts.get j).2 := by
    fin_cases j
    · exact φ_eq_of_checks packet39Lower0_check0 c
    · exact φ_eq_of_checks packet39Lower0_check1 c
    · exact φ_eq_of_checks packet39Lower0_check2 c
    · exact φ_eq_of_checks packet39Lower0_check3 c
    · exact φ_eq_of_checks packet39Lower0_check4 c
    · exact φ_eq_of_checks packet39Lower0_check5 c
    · exact φ_eq_of_checks packet39Lower0_check6 c
    · exact φ_eq_of_checks packet39Lower0_check7 c
    · exact φ_eq_of_checks packet39Lower0_check8 c
  have he := φ_seriesOf_chunks 3 c (fun v ↦ packet39 (Fin.insertNth 0 false v)) packet39Lower0Parts
    (List.forall_mem_iff_get.mpr checks)
  rw [packet39Lower0_terms] at he
  exact he.trans (φ_eq_of_checks packet39Lower0_sum c)

end IntegrableSystems.BHCC.AllMinusQuadrics
