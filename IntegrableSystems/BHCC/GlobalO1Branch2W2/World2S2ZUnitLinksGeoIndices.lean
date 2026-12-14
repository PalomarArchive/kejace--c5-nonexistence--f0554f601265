/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksL3Cert

/-! # Finite orbit coordinates for the nonlinear L3 restriction

Generated finite tables; checked with Python, not compiled with Lean.
-/

@[expose] public section

set_option maxHeartbeats 1600000

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.Cube

/-- The eleven target-orbit labels, in the order of `sigmaRows`. -/
def sigmaProject : Fin 3 → Fin 15 → Fin 11
  | 0 => ![0, 1, 1, 2, 3, 4, 5, 6, 5, 6, 7, 8, 8, 9, 10]
  | 1 => ![0, 1, 2, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 9, 10]
  | 2 => ![0, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 9, 10, 10]

/-- Nineteen representatives of the symmetric initial-coordinate orbits. -/
def delta19Rep : Fin 3 → Fin 19 → Fin 26
  | 0 => ![0, 1, 3, 4, 5, 7, 8, 9, 10, 13, 14, 15, 16, 19, 20, 21, 22, 23, 25]
  | 1 => ![0, 1, 2, 4, 5, 6, 8, 9, 11, 12, 13, 15, 17, 18, 19, 21, 22, 24, 25]
  | 2 => ![0, 1, 2, 3, 5, 6, 7, 9, 10, 12, 14, 15, 16, 18, 20, 21, 23, 24, 25]

/-- Assign every initial column to one of its nineteen symmetric-coordinate orbits. -/
def delta19Index : Fin 3 → Fin 26 → Fin 19
  | 0 => ![0, 1, 2, 2, 3, 4, 5, 5, 6, 7, 8, 9, 10,
    9, 10, 11, 12, 13, 14, 13, 14, 15, 16, 17, 18, 18]
  | 1 => ![0, 1, 2, 3, 3, 4, 5, 6, 6, 7, 8, 8, 9,
    10, 11, 11, 12, 12, 13, 14, 15, 15, 16, 17, 17, 18]
  | 2 => ![0, 1, 2, 3, 4, 4, 5, 6, 7, 7, 8, 9, 9,
    10, 10, 11, 12, 13, 13, 14, 14, 15, 16, 16, 17, 18]

theorem delta19Rep_index : ∀ pair : Fin 3, ∀ col : Fin 26,
    delta19Rep pair (delta19Index pair col) = deltaColumn pair.succ col := by decide

theorem delta19Index_rep : ∀ pair : Fin 3, ∀ col : Fin 19,
    delta19Index pair (delta19Rep pair col) = col := by decide

theorem sigmaProject_rows : ∀ pair : Fin 3, ∀ r : Fin 11,
    sigmaProject pair (sigmaRows pair r) = r := by decide

theorem sigmaProject_weight : ∀ pair : Fin 3, ∀ r : Fin 15,
    weight (v4Low (sigmaRows pair (sigmaProject pair r))) = weight (v4Low r) := by decide

theorem sigmaEmbed_project {K : Type*} (pair : Fin 3) (w : Fin 11 → K) (r : Fin 15) :
    sigmaEmbed pair w r = w (sigmaProject pair r) := by
  fin_cases pair <;> fin_cases r <;> rfl

/-- The direction substitution uses nineteen variables, with no extra source directions. -/
def geoDirectionIndex (pair : Fin 3) (S : Vertex 5) : Fin 19 :=
  delta19Index pair ((v5InitIdx S).getD 0)

theorem geoDirectionIndex_delta : ∀ pair : Fin 3, ∀ M : InitialVertex 4,
    geoDirectionIndex pair (deltaRep pair.succ M).val = geoDirectionIndex pair M.val := by decide

/-- Canonical lower-face representative for the symmetric pair. -/
def geoFaceRep (pair : Fin 3) (m : Fin 5) : Fin 5 :=
  if m = pair.succ.succ then pair.succ.castSucc else m

/-- Codes for the symmetric upper profile on helper face zero. -/
def geoUpperCode (pair : Fin 3) (r : Fin 15) : Option (InitialVertex 4 ⊕ Fin 5) :=
  let S := Fin.insertNth (0 : Fin 5) true (v4Low r)
  if h : weight S < 4 then some (Sum.inl (deltaRep pair.succ ⟨S, h⟩))
  else if weight S = 4 then some (Sum.inr (geoFaceRep pair (missCoord S)))
  else none

theorem geoUpperCode_project : ∀ pair : Fin 3, ∀ r : Fin 15,
    geoUpperCode pair r = geoUpperCode pair (sigmaRows pair (sigmaProject pair r)) := by
  have hinj : Function.Injective (fun s : Option (InitialVertex 4 ⊕ Fin 5) ↦
      (s.map (Sum.elim some (fun _ ↦ none)),
        s.map (Sum.elim (fun _ ↦ none) some))) := by
    intro a b hab
    rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> simpa using hab
  intro pair r
  apply hinj
  apply Prod.ext
  · revert pair r
    decide
  · revert pair r
    decide

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
