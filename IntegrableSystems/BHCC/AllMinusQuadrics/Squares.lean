module

public import IntegrableSystems.BHCC.AllMinusQuadrics.PackedGeneratorsData

/-! Integer square identities for the actual all-minus third-jet residuals. -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open CubeType.JetCert CubeType.TropicalCross

def cofactors0 : List FPoly :=
  [-24, -6, 21, 45, 9, 8, -65, -15, -102, 52, 27, -3, 24, 38, -59, 2, -49, -6, -52, 20, -9, -48, -30, -3, 15, 0, 0, 30, 21, 3, 0, 3, -12, 0, -24, 48, 0, -6, 36, 3, -13, 6, -29, 0, 10, -7, -14, 3, 0, 0, 0, 0, 12, 0, 0, 0, 0, 36, 0, -12, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square0_checked : certOk packedGenerators cofactors0 (FPoly.var 0)
    12 2 = true := by
  decide +kernel

theorem parameter0_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 0 = 0 := by
  by_contra hn
  exact false_of_certOk square0_checked h (by simpa using hn)

def cofactors1 : List FPoly :=
  [-90, 108, 111, 327, 51, -146, -385, -303, -228, 128, 255, 93, 24, 94, -361, 280, -239, -36, -260, 262, 69, -162, -72, -93, -57, -36, 72, 138, 87, 57, 36, 129, 0, 54, 0, 0, 108, -222, 36, 9, -107, 42, -151, -108, 122, 7, -130, 9, -36, 0, 0, 0, 36, 0, -108, -72, 36, 144, 36, -36, -36, 0, 0, -36, -36, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square1_checked : certOk packedGenerators cofactors1 (FPoly.var 1)
    36 2 = true := by
  decide +kernel

theorem parameter1_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 1 = 0 := by
  by_contra hn
  exact false_of_certOk square1_checked h (by simpa using hn)

def cofactors2 : List FPoly :=
  [-54, 108, -75, 69, -177, -13, 67, -129, 210, -14, 114, 42, -6, -82, 106, 20, 134, 0, 119, 38, 66, -18, 18, -60, -60, 0, 36, -48, -51, 42, 36, 132, 27, -27, 144, -198, -36, -120, 0, 9, -7, 12, 13, -54, 10, 41, 10, 9, -36, 0, 0, 0, 0, 0, -36, 36, -36, 0, 0, 36, 0, 0, -9, -36, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square2_checked : certOk packedGenerators cofactors2 (FPoly.var 2)
    36 2 = true := by
  decide +kernel

theorem parameter2_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 2 = 0 := by
  by_contra hn
  exact false_of_certOk square2_checked h (by simpa using hn)

def cofactors3 : List FPoly :=
  [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square3_checked : certOk packedGenerators cofactors3 (FPoly.var 3)
    2 2 = true := by
  decide +kernel

theorem parameter3_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 3 = 0 := by
  by_contra hn
  exact false_of_certOk square3_checked h (by simpa using hn)

def cofactors4 : List FPoly :=
  [-120, 144, 543, 687, 1044, -794, -694, -894, -399, 599, 525, 345, -162, 493, -817, 823, -527, -72, -770, 640, 246, -264, -204, -285, -213, -72, 72, 504, 546, 345, -48, 285, 138, 42, 0, 12, 414, -594, 168, -108, -320, 138, -496, -180, 428, -254, -436, 0, -96, -24, -96, 0, 72, 36, -216, -216, 72, 288, 72, -168, -72, 0, -18, 0, -72, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square4_checked : certOk packedGenerators cofactors4 (FPoly.var 4)
    72 2 = true := by
  decide +kernel

theorem parameter4_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 4 = 0 := by
  by_contra hn
  exact false_of_certOk square4_checked h (by simpa using hn)

def cofactors5 : List FPoly :=
  [0, 0, -3, -3, -7, -6, -5, -13, -6, 8, -3, -3, -2, -4, -5, 4, -3, 0, -4, 6, 1, 0, 0, 3, 3, 0, 0, 6, 3, -3, 0, -3, 0, 0, 0, 0, -4, 6, 0, 1, -3, 2, -3, 0, 2, -1, -2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square5_checked : certOk packedGenerators cofactors5 (FPoly.var 5)
    4 2 = true := by
  decide +kernel

theorem parameter5_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 5 = 0 := by
  by_contra hn
  exact false_of_certOk square5_checked h (by simpa using hn)

def cofactors6 : List FPoly :=
  [-20, 24, 87, 111, 71, -63, -113, -85, -96, 74, 84, 54, 20, 68, -148, 116, -84, -12, -109, 90, 40, -44, -34, -44, -32, -12, 12, 70, 57, 54, -8, 44, 23, 7, 0, 2, 48, -92, 28, 3, -43, 16, -65, -30, 42, -15, -54, 3, -16, -4, -16, 0, 12, 0, -36, -36, 12, 48, 12, -28, -12, 0, -3, 0, -12, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square6_checked : certOk packedGenerators cofactors6 (FPoly.var 6)
    12 2 = true := by
  decide +kernel

theorem parameter6_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 6 = 0 := by
  by_contra hn
  exact false_of_certOk square6_checked h (by simpa using hn)

def cofactors7 : List FPoly :=
  [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square7_checked : certOk packedGenerators cofactors7 (FPoly.var 7)
    2 2 = true := by
  decide +kernel

theorem parameter7_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 7 = 0 := by
  by_contra hn
  exact false_of_certOk square7_checked h (by simpa using hn)

def cofactors8 : List FPoly :=
  [0, 0, -9, -9, -27, 32, -11, -39, 36, 22, -9, -9, 6, -16, -11, 14, -7, 0, -10, 20, 15, 0, 0, 9, 9, 0, 0, -6, -15, -9, 0, -9, 0, 0, 0, 0, -12, 18, 0, 3, -1, 6, -5, 0, 10, 5, -2, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square8_checked : certOk packedGenerators cofactors8 (FPoly.var 8)
    12 2 = true := by
  decide +kernel

theorem parameter8_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 8 = 0 := by
  by_contra hn
  exact false_of_certOk square8_checked h (by simpa using hn)

def cofactors9 : List FPoly :=
  [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square9_checked : certOk packedGenerators cofactors9 (FPoly.var 9)
    2 2 = true := by
  decide +kernel

theorem parameter9_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 9 = 0 := by
  by_contra hn
  exact false_of_certOk square9_checked h (by simpa using hn)

def cofactors10 : List FPoly :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0].map (fun z ↦ if z = 0 then [] else FPoly.const z)

theorem square10_checked : certOk packedGenerators cofactors10 (FPoly.var 10)
    2 2 = true := by
  decide +kernel

theorem parameter10_eq_zero {K : Type*} [Field K] [CharZero K] (c : ℕ → K)
    (h : ∀ g ∈ packedGenerators, FPoly.eval g c = 0) : c 10 = 0 := by
  by_contra hn
  exact false_of_certOk square10_checked h (by simpa using hn)

end IntegrableSystems.BHCC.AllMinusQuadrics
