module

/-!
# Streaming 16-bit Word-Packed Row Decoder for `Torus.RowTrie` / `LinRow`

Decodes a sparse polynomial row `List (Nat × List (Int × List (Nat × Nat)))` packed as
16-bit words inside 512-bit (32-word) `Nat` chunks. Uses a direct-style streaming state
machine with literal divisors (`Nat.mod`/`Nat.div` by `65536`, `Nat.beq`, `Int.negOfNat`,
no `2^16` or `Nat.decEq` inside the loop) that emits each `(col, poly)` entry immediately
without whole-row accumulator reversal, keeping per-`whnf` reduction fuel tiny for `con-ron`
and `nanoda`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.RowTriePack

/-- Decoder state machine for streaming `List (Nat × FPoly)` rows from 16-bit words. -/
inductive URSt where
  | entry
  | poly (col : Nat) (accPoly : List (Int × List (Nat × Nat)))
  | term (col : Nat) (remT : Nat) (accPoly : List (Int × List (Nat × Nat)))
  | coeff (col : Nat) (remT : Nat) (remC : Nat) (nvars : Nat) (neg : Bool) (a pl : Nat)
      (accPoly : List (Int × List (Nat × Nat)))
  | var (col : Nat) (remT : Nat) (remV : Nat) (c : Int) (m : List (Nat × Nat))
      (accPoly : List (Int × List (Nat × Nat)))
  | exp (col : Nat) (remT : Nat) (remV : Nat) (c : Int) (v : Nat) (m : List (Nat × Nat))
      (accPoly : List (Int × List (Nat × Nat)))

/-- Streaming worker decoding `rem` 16-bit words from 32-word (512-bit) `Nat` chunks. -/
def urGo : Nat → Nat → Nat → List Nat → URSt → List (Nat × List (Int × List (Nat × Nat)))
  | 0, _, _, _, _ => []
  | _ + 1, 0, _, [], _ => []
  | rem + 1, 0, _, n :: ns, st =>
    let w := Nat.mod n 65536
    let n' := Nat.div n 65536
    match st with
    | .entry => urGo rem 31 n' ns (.poly (Nat.sub w 1) [])
    | .poly col accP =>
      match w with
      | 0 => (col, accP.reverse) :: urGo rem 31 n' ns .entry
      | nt => urGo rem 31 n' ns (.term col nt accP)
    | .term col remT accP =>
      let tag := Nat.mod w 4
      let neg := Nat.beq (Nat.mod (Nat.div w 4) 2) 1
      match tag with
      | 0 =>
        let mag := Nat.div w 8
        let c := if neg then Int.negOfNat mag else Int.ofNat mag
        let accP' := (c, []) :: accP
        match remT with
        | 1 => (col, accP'.reverse) :: urGo rem 31 n' ns .entry
        | r => urGo rem 31 n' ns (.term col (Nat.sub r 1) accP')
      | 1 =>
        let v := Nat.mod (Nat.div w 8) 8
        let e := Nat.mod (Nat.div w 64) 16
        let mag := Nat.div w 1024
        let c := if neg then Int.negOfNat mag else Int.ofNat mag
        let accP' := (c, [(v, e)]) :: accP
        match remT with
        | 1 => (col, accP'.reverse) :: urGo rem 31 n' ns .entry
        | r => urGo rem 31 n' ns (.term col (Nat.sub r 1) accP')
      | _ =>
        let kc := Nat.mod (Nat.div w 8) 32
        let nv := Nat.div w 256
        match kc with
        | 0 =>
          let c := Int.ofNat 0
          match nv with
          | 0 =>
            let accP' := (c, []) :: accP
            match remT with
            | 1 => (col, accP'.reverse) :: urGo rem 31 n' ns .entry
            | r => urGo rem 31 n' ns (.term col (Nat.sub r 1) accP')
          | nv => urGo rem 31 n' ns (.var col remT nv c [] accP)
        | kc => urGo rem 31 n' ns (.coeff col remT kc nv neg 0 1 accP)
    | .coeff col remT remC nv neg a pl accP =>
      let a' := Nat.add a (Nat.mul w pl)
      match remC with
      | 1 =>
        let c := if neg then Int.negOfNat a' else Int.ofNat a'
        match nv with
        | 0 =>
          let accP' := (c, []) :: accP
          match remT with
          | 1 => (col, accP'.reverse) :: urGo rem 31 n' ns .entry
          | r => urGo rem 31 n' ns (.term col (Nat.sub r 1) accP')
        | nv => urGo rem 31 n' ns (.var col remT nv c [] accP)
      | rc => urGo rem 31 n' ns (.coeff col remT (Nat.sub rc 1) nv neg a' (Nat.mul pl 65536) accP)
    | .var col remT remV c m accP =>
      urGo rem 31 n' ns (.exp col remT remV c w m accP)
    | .exp col remT remV c v m accP =>
      let m' := (v, w) :: m
      match remV with
      | 1 =>
        let accP' := (c, m'.reverse) :: accP
        match remT with
        | 1 => (col, accP'.reverse) :: urGo rem 31 n' ns .entry
        | r => urGo rem 31 n' ns (.term col (Nat.sub r 1) accP')
      | rv => urGo rem 31 n' ns (.var col remT (Nat.sub rv 1) c m' accP)
  | rem + 1, k + 1, n, ns, st =>
    let w := Nat.mod n 65536
    let n' := Nat.div n 65536
    match st with
    | .entry => urGo rem k n' ns (.poly (Nat.sub w 1) [])
    | .poly col accP =>
      match w with
      | 0 => (col, accP.reverse) :: urGo rem k n' ns .entry
      | nt => urGo rem k n' ns (.term col nt accP)
    | .term col remT accP =>
      let tag := Nat.mod w 4
      let neg := Nat.beq (Nat.mod (Nat.div w 4) 2) 1
      match tag with
      | 0 =>
        let mag := Nat.div w 8
        let c := if neg then Int.negOfNat mag else Int.ofNat mag
        let accP' := (c, []) :: accP
        match remT with
        | 1 => (col, accP'.reverse) :: urGo rem k n' ns .entry
        | r => urGo rem k n' ns (.term col (Nat.sub r 1) accP')
      | 1 =>
        let v := Nat.mod (Nat.div w 8) 8
        let e := Nat.mod (Nat.div w 64) 16
        let mag := Nat.div w 1024
        let c := if neg then Int.negOfNat mag else Int.ofNat mag
        let accP' := (c, [(v, e)]) :: accP
        match remT with
        | 1 => (col, accP'.reverse) :: urGo rem k n' ns .entry
        | r => urGo rem k n' ns (.term col (Nat.sub r 1) accP')
      | _ =>
        let kc := Nat.mod (Nat.div w 8) 32
        let nv := Nat.div w 256
        match kc with
        | 0 =>
          let c := Int.ofNat 0
          match nv with
          | 0 =>
            let accP' := (c, []) :: accP
            match remT with
            | 1 => (col, accP'.reverse) :: urGo rem k n' ns .entry
            | r => urGo rem k n' ns (.term col (Nat.sub r 1) accP')
          | nv => urGo rem k n' ns (.var col remT nv c [] accP)
        | kc => urGo rem k n' ns (.coeff col remT kc nv neg 0 1 accP)
    | .coeff col remT remC nv neg a pl accP =>
      let a' := Nat.add a (Nat.mul w pl)
      match remC with
      | 1 =>
        let c := if neg then Int.negOfNat a' else Int.ofNat a'
        match nv with
        | 0 =>
          let accP' := (c, []) :: accP
          match remT with
          | 1 => (col, accP'.reverse) :: urGo rem k n' ns .entry
          | r => urGo rem k n' ns (.term col (Nat.sub r 1) accP')
        | nv => urGo rem k n' ns (.var col remT nv c [] accP)
      | rc => urGo rem k n' ns (.coeff col remT (Nat.sub rc 1) nv neg a' (Nat.mul pl 65536) accP)
    | .var col remT remV c m accP =>
      urGo rem k n' ns (.exp col remT remV c w m accP)
    | .exp col remT remV c v m accP =>
      let m' := (v, w) :: m
      match remV with
      | 1 =>
        let accP' := (c, m'.reverse) :: accP
        match remT with
        | 1 => (col, accP'.reverse) :: urGo rem k n' ns .entry
        | r => urGo rem k n' ns (.term col (Nat.sub r 1) accP')
      | rv => urGo rem k n' ns (.var col remT (Nat.sub rv 1) c m' accP)

/-- Decode a 16-bit word-packed `LinRow` from `len` words stored in 32-word `Nat` chunks. -/
def ur (len : Nat) (cs : List Nat) : List (Nat × List (Int × List (Nat × Nat))) :=
  urGo len 0 0 cs .entry

end IntegrableSystems.BHCC.QuadricCert.RowTriePack
