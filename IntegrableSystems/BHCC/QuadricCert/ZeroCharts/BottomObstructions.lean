module

public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.FastJet

/-!
# Single-monomial third-jet bottom obstructions for all 14 proper zero strata

For each nonempty proper `Z ⊂ Fin 4`, a single polarized third-jet monomial evaluates on
`hKnown Z r a κ` to `coeff * (∏ r_i^e_i) * κ * a_0 * (r_axis + 1)?`, forcing `κ * a_0 = 0`
and hence contradicting `Irreducible ∧ FullSupport`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroCharts

open Cube MvPolynomial Function ConstantGradient
  CubeType.TropicalCross CubeType.JetCert IntegrableSystems.BHCC.QuadricCert

private def Z_0 : Fin 4 → Bool := fun | 0 => true | 1 => false | 2 => false | 3 => false
private theorem bottomCheck_0 :
    pbeq (thirdJetKnownFast Z_0 2 0 20 23)
         (bottomObstructionPoly (2) 0 2 1 0 none) = true :=
  by decide +kernel

theorem bottom_false_0 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_0 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_0 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_0 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_0 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_0 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    2 0 20 23 (2) 0 2 1 0 none
    (by decide)
    (fun h ↦ absurd rfl h) (fun _ ↦ hZne 1 rfl) (fun _ ↦ hZne 2 rfl) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_0

private def Z_1 : Fin 4 → Bool := fun | 0 => false | 1 => true | 2 => false | 3 => false
private theorem bottomCheck_1 :
    pbeq (thirdJetKnownFast Z_1 1 1 21 25)
         (bottomObstructionPoly (2) 3 0 1 0 none) = true :=
  by decide +kernel

theorem bottom_false_1 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_1 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_1 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_1 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_1 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_1 ⟨1, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 21 25 (2) 3 0 1 0 none
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 2 rfl) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_1

private def Z_2 : Fin 4 → Bool := fun | 0 => false | 1 => false | 2 => true | 3 => false
private theorem bottomCheck_2 :
    pbeq (thirdJetKnownFast Z_2 1 1 24 25)
         (bottomObstructionPoly (2) 3 1 0 0 none) = true :=
  by decide +kernel

theorem bottom_false_2 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_2 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_2 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_2 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_2 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_2 ⟨2, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 24 25 (2) 3 1 0 0 none
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun _ ↦ hZne 1 rfl) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_2

private def Z_3 : Fin 4 → Bool := fun | 0 => false | 1 => false | 2 => false | 3 => true
private theorem bottomCheck_3 :
    pbeq (thirdJetKnownFast Z_3 1 1 24 25)
         (bottomObstructionPoly (2) 3 1 0 0 none) = true :=
  by decide +kernel

theorem bottom_false_3 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_3 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_3 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_3 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_3 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_3 ⟨3, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 24 25 (2) 3 1 0 0 none
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun _ ↦ hZne 1 rfl) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_3

private def Z_01 : Fin 4 → Bool := fun | 0 => true | 1 => true | 2 => false | 3 => false
private theorem bottomCheck_01 :
    pbeq (thirdJetKnownFast Z_01 1 1 11 18)
         (bottomObstructionPoly (2) 0 0 3 1 none) = true :=
  by decide +kernel

theorem bottom_false_01 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_01 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_01 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_01 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_01 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_01 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 11 18 (2) 0 0 3 1 none
    (by decide)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 2 rfl) (fun _ ↦ hZne 3 rfl)
    (fun _ h ↦ by cases h) bottomCheck_01

private def Z_02 : Fin 4 → Bool := fun | 0 => true | 1 => false | 2 => true | 3 => false
private theorem bottomCheck_02 :
    pbeq (thirdJetKnownFast Z_02 1 1 13 23)
         (bottomObstructionPoly (2) 0 3 0 1 none) = true :=
  by decide +kernel

theorem bottom_false_02 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_02 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_02 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_02 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_02 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_02 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 13 23 (2) 0 3 0 1 none
    (by decide)
    (fun h ↦ absurd rfl h) (fun _ ↦ hZne 1 rfl) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 3 rfl)
    (fun _ h ↦ by cases h) bottomCheck_02

private def Z_03 : Fin 4 → Bool := fun | 0 => true | 1 => false | 2 => false | 3 => true
private theorem bottomCheck_03 :
    pbeq (thirdJetKnownFast Z_03 1 1 20 23)
         (bottomObstructionPoly (2) 0 3 1 0 none) = true :=
  by decide +kernel

theorem bottom_false_03 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_03 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_03 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_03 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_03 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_03 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 20 23 (2) 0 3 1 0 none
    (by decide)
    (fun h ↦ absurd rfl h) (fun _ ↦ hZne 1 rfl) (fun _ ↦ hZne 2 rfl) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_03

private def Z_12 : Fin 4 → Bool := fun | 0 => false | 1 => true | 2 => true | 3 => false
private theorem bottomCheck_12 :
    pbeq (thirdJetKnownFast Z_12 1 1 14 25)
         (bottomObstructionPoly (2) 3 0 0 1 none) = true :=
  by decide +kernel

theorem bottom_false_12 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_12 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_12 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_12 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_12 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_12 ⟨1, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 14 25 (2) 3 0 0 1 none
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 3 rfl)
    (fun _ h ↦ by cases h) bottomCheck_12

private def Z_13 : Fin 4 → Bool := fun | 0 => false | 1 => true | 2 => false | 3 => true
private theorem bottomCheck_13 :
    pbeq (thirdJetKnownFast Z_13 1 1 21 25)
         (bottomObstructionPoly (2) 3 0 1 0 none) = true :=
  by decide +kernel

theorem bottom_false_13 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_13 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_13 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_13 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_13 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_13 ⟨1, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 21 25 (2) 3 0 1 0 none
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 2 rfl) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_13

private def Z_23 : Fin 4 → Bool := fun | 0 => false | 1 => false | 2 => true | 3 => true
private theorem bottomCheck_23 :
    pbeq (thirdJetKnownFast Z_23 1 1 24 25)
         (bottomObstructionPoly (2) 3 1 0 0 none) = true :=
  by decide +kernel

theorem bottom_false_23 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_23 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_23 i = false → r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_23 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_23 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_23 ⟨2, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 24 25 (2) 3 1 0 0 none
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun _ ↦ hZne 1 rfl) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
    (fun _ h ↦ by cases h) bottomCheck_23

private def Z_012 : Fin 4 → Bool := fun | 0 => true | 1 => true | 2 => true | 3 => false
private theorem bottomCheck_012 :
    pbeq (thirdJetKnownFast Z_012 1 1 7 7)
         (bottomObstructionPoly (2) 0 0 0 3 (some 3)) = true :=
  by decide +kernel

theorem bottom_false_012 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_012 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_012 i = false → r i ≠ 0)
    (hplus : r 3 + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_012 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_012 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_012 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 7 7 (2) 0 0 0 3 (some 3)
    (by decide)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 3 rfl)
    (fun j hj ↦ by cases hj; exact hplus) bottomCheck_012

private def Z_013 : Fin 4 → Bool := fun | 0 => true | 1 => true | 2 => false | 3 => true
private theorem bottomCheck_013 :
    pbeq (thirdJetKnownFast Z_013 1 1 18 18)
         (bottomObstructionPoly (2) 0 0 3 0 (some 2)) = true :=
  by decide +kernel

theorem bottom_false_013 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_013 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_013 i = false → r i ≠ 0)
    (hplus : r 2 + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_013 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_013 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_013 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 18 18 (2) 0 0 3 0 (some 2)
    (by decide)
    (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun _ ↦ hZne 2 rfl) (fun h ↦ absurd rfl h)
    (fun j hj ↦ by cases hj; exact hplus) bottomCheck_013

private def Z_023 : Fin 4 → Bool := fun | 0 => true | 1 => false | 2 => true | 3 => true
private theorem bottomCheck_023 :
    pbeq (thirdJetKnownFast Z_023 1 1 23 23)
         (bottomObstructionPoly (2) 0 3 0 0 (some 1)) = true :=
  by decide +kernel

theorem bottom_false_023 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_023 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_023 i = false → r i ≠ 0)
    (hplus : r 1 + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_023 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_023 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_023 ⟨0, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    1 1 23 23 (2) 0 3 0 0 (some 1)
    (by decide)
    (fun h ↦ absurd rfl h) (fun _ ↦ hZne 1 rfl) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
    (fun j hj ↦ by cases hj; exact hplus) bottomCheck_023

private def Z_123 : Fin 4 → Bool := fun | 0 => false | 1 => true | 2 => true | 3 => true
private theorem bottomCheck_123 :
    pbeq (thirdJetKnownFast Z_123 2 4 25 25)
         (bottomObstructionPoly (-2) 3 0 0 0 (some 0)) = true :=
  by decide +kernel

theorem bottom_false_123 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hZ0 : ∀ i : Fin 4, Z_123 i = true → r i = 0)
    (hZne : ∀ i : Fin 4, Z_123 i = false → r i ≠ 0)
    (hplus : r 0 + 1 ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars)
    (a : Fin 16 → K) (κ : K)
    (ha : ∀ v : Fin 16, inS Z_123 v = true → a v = 0)
    (hh : ∀ k : Fin 120, h k = hKnown Z_123 r a κ k) :
    False :=
  false_of_hKnown_bottom_monom_fast Z_123 ⟨1, rfl⟩ hZ0 hc hirr hsupp a κ ha hh
    2 4 25 25 (-2) 3 0 0 0 (some 0)
    (by decide)
    (fun _ ↦ hZne 0 rfl) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h) (fun h ↦ absurd rfl h)
    (fun j hj ↦ by cases hj; exact hplus) bottomCheck_123

end IntegrableSystems.BHCC.QuadricCert.ZeroCharts
