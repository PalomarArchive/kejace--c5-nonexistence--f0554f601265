module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step14_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step14_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step14_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step14_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step14_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step14_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step14_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step14_sub0 : List BankStep := [
  .comb 6243 [(6155,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6244 [(6156,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6245 [(6157,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 1)])],
  .comb 6246 [(3689,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub0 = true := by decide +kernel

def _p_Chart1_Step14_sub1 : List BankStep := [
  .comb 6247 [(3706,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6248 [(6158,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6249 [(6159,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6250 [(6161,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub1 = true := by decide +kernel

def _p_Chart1_Step14_sub2 : List BankStep := [
  .comb 6251 [(6163,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6252 [(6164,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 1)])],
  .comb 6253 [(6066,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 3 2),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 3 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 1 3 2)])],
  .comb 6254 [(6080,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub2 = true := by decide +kernel

def _p_Chart1_Step14_sub3 : List BankStep := [
  .comb 6255 [(6081,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6256 [(6087,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 1 2 2)])],
  .comb 6257 [(6088,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 2 1)])],
  .comb 6258 [(6069,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub3 = true := by decide +kernel

def _p_Chart1_Step14_sub4 : List BankStep := [
  .comb 6259 [(6070,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 3 1)])],
  .comb 6260 [(6189,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6261 [(6169,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 3 2)])],
  .comb 6262 [(6170,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub4 = true := by decide +kernel

def _p_Chart1_Step14_sub5 : List BankStep := [
  .comb 6263 [(6171,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6264 [(3292,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6265 [(6172,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 1)])],
  .comb 6266 [(6175,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub5 = true := by decide +kernel

def _p_Chart1_Step14_sub6 : List BankStep := [
  .comb 6267 [(6192,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6268 [(2896,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 1)])],
  .comb 6269 [(6174,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 1 2)])],
  .comb 6270 [(6149,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub6 = true := by decide +kernel

def _p_Chart1_Step14_sub7 : List BankStep := [
  .comb 6271 [(6177,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 2 1 1 2 2)])],
  .comb 6272 [(6178,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 2 2),_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6273 [(6179,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2)])],
  .comb 6274 [(6180,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub7 = true := by decide +kernel

def _p_Chart1_Step14_sub8 : List BankStep := [
  .comb 6275 [(6182,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])],
  .comb 6276 [(6183,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 2 2 1 3 1)])],
  .comb 6277 [(6184,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 2)])],
  .comb 6278 [(6072,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 2),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub8 = true := by decide +kernel

def _p_Chart1_Step14_sub9 : List BankStep := [
  .comb 6279 [(6093,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 3)])],
  .comb 6280 [(6095,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 3 2 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 2)])],
  .comb 6281 [(6075,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 3)])],
  .comb 6282 [(6061,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub9 = true := by decide +kernel

def _p_Chart1_Step14_sub10 : List BankStep := [
  .comb 6283 [(6096,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(2792,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 3)])],
  .comb 6284 [(6269,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6212,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 1 1)])],
  .divGuard 6285 6284 2,
  .comb 6286 [(6266,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6212,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub10 = true := by decide +kernel

def _p_Chart1_Step14_sub11 : List BankStep := [
  .divGuard 6287 6286 2,
  .comb 6288 [(6268,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6212,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6289 [(4545,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6290 [(6256,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub11 = true := by decide +kernel

def _p_Chart1_Step14_sub12 : List BankStep := [
  .comb 6291 [(6132,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 2 (_p_Chart1_Step14_m3 1 1 2 1 3 2)])],
  .comb 6292 [(6043,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6293 [(5677,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 2 3 1)])],
  .comb 6294 [(5661,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub12 = true := by decide +kernel

def _p_Chart1_Step14_sub13 : List BankStep := [
  .comb 6295 [(6133,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 1 3 1)])],
  .comb 6296 [(5676,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 3 1)])],
  .comb 6297 [(6134,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m3 0 1 2 1 3 2)])],
  .comb 6298 [(6288,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub13 = true := by decide +kernel

def _p_Chart1_Step14_sub14 : List BankStep := [
  .comb 6299 [(5867,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 3 1)])],
  .comb 6300 [(6135,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 2 2 1 3 1)])],
  .comb 6301 [(5523,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 3 1)])],
  .comb 6302 [(4585,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub14 = true := by decide +kernel

def _p_Chart1_Step14_sub15 : List BankStep := [
  .comb 6303 [(4597,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])],
  .comb 6304 [(4568,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 2 1 2 2 1 3 1)])],
  .comb 6305 [(6208,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 1)])],
  .comb 6306 [(6279,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub15 = true := by decide +kernel

def _p_Chart1_Step14_sub16 : List BankStep := [
  .comb 6307 [(6280,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 2 1)])],
  .comb 6308 [(5691,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 2 3 1)])],
  .comb 6309 [(6283,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6310 [(6037,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5403,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub16 = true := by decide +kernel

def _p_Chart1_Step14_sub17 : List BankStep := [
  .comb 6311 [(5868,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6312 [(5722,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6313 [(5853,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])],
  .comb 6314 [(5872,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub17 = true := by decide +kernel

def _p_Chart1_Step14_sub18 : List BankStep := [
  .comb 6315 [(5651,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6316 [(5886,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6317 [(6202,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 3 1)])],
  .comb 6318 [(5897,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub18 = true := by decide +kernel

def _p_Chart1_Step14_sub19 : List BankStep := [
  .comb 6319 [(5658,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 1 1)])],
  .comb 6320 [(5409,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 2 1)])],
  .comb 6321 [(6056,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6322 [(6044,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub19 = true := by decide +kernel

def _p_Chart1_Step14_sub20 : List BankStep := [
  .comb 6323 [(6263,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6324 [(6005,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])],
  .comb 6325 [(5866,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 2 1)])],
  .comb 6326 [(6122,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub20 = true := by decide +kernel

def _p_Chart1_Step14_sub21 : List BankStep := [
  .comb 6327 [(5891,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2)])],
  .comb 6328 [(5889,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 2)])],
  .comb 6329 [(5890,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])],
  .comb 6330 [(6310,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub21 = true := by decide +kernel

def _p_Chart1_Step14_sub22 : List BankStep := [
  .comb 6331 [(6045,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 3 2)])],
  .comb 6332 [(5995,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 3 2)])],
  .comb 6333 [(5997,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])],
  .comb 6334 [(5879,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub22 = true := by decide +kernel

def _p_Chart1_Step14_sub23 : List BankStep := [
  .comb 6335 [(5880,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5585,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 2 1)])],
  .comb 6336 [(5208,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(6015,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 0 1)])],
  .divGuard 6337 6336 3,
  .comb 6338 [(5883,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(6337,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub23 = true := by decide +kernel

def _p_Chart1_Step14_sub24 : List BankStep := [
  .divGuard 6339 6338 0,
  .comb 6340 [(4723,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(4474,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6341 [(5558,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5492,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 2 1)])],
  .divGuard 6342 6341 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub24 = true := by decide +kernel

def _p_Chart1_Step14_sub25 : List BankStep := [
  .comb 6343 [(5557,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5492,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 3 1)])],
  .divGuard 6344 6343 1,
  .comb 6345 [(5516,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(6342,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6346 [(6344,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(6345,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub25 = true := by decide +kernel

def _p_Chart1_Step14_sub26 : List BankStep := [
  .comb 6347 [(6264,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(3215,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0])],
  .comb 6348 [(6265,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(3215,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6349 [(6173,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(3215,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 0 1)])],
  .divGuard 6350 6349 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub26 = true := by decide +kernel

def _p_Chart1_Step14_sub27 : List BankStep := [
  .comb 6351 [(6186,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4527,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 1)])],
  .comb 6352 [(6230,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5129,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0])],
  .comb 6353 [(6233,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6198,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 1 1)])],
  .divGuard 6354 6353 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub27 = true := by decide +kernel

def _p_Chart1_Step14_sub28 : List BankStep := [
  .comb 6355 [(6232,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6198,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 0 1)])],
  .divGuard 6356 6355 2,
  .comb 6357 [(6162,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6358 [(6160,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub28 = true := by decide +kernel

def _p_Chart1_Step14_sub29 : List BankStep := [
  .comb 6359 [(6025,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 2 1)])],
  .comb 6360 [(5958,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 3 1)])],
  .comb 6361 [(6329,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6362 [(6316,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub29 = true := by decide +kernel

def _p_Chart1_Step14_sub30 : List BankStep := [
  .comb 6363 [(5885,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6364 [(6303,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])],
  .comb 6365 [(6289,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6027,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 1 2 1)])],
  .comb 6366 [(5852,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub30 = true := by decide +kernel

def _p_Chart1_Step14_sub31 : List BankStep := [
  .comb 6367 [(6311,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 2)])],
  .comb 6368 [(6312,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6369 [(5884,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2)])],
  .comb 6370 [(6363,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub31 = true := by decide +kernel

def _p_Chart1_Step14_sub32 : List BankStep := [
  .comb 6371 [(6315,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6372 [(5862,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 1 1 2 1 3 2)])],
  .comb 6373 [(5863,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 2 3 1)])],
  .comb 6374 [(6254,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub32 = true := by decide +kernel

def _p_Chart1_Step14_sub33 : List BankStep := [
  .comb 6375 [(5495,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 1)])],
  .comb 6376 [(6055,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6377 [(6118,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 0 1)])],
  .comb 6378 [(6261,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub33 = true := by decide +kernel

def _p_Chart1_Step14_sub34 : List BankStep := [
  .comb 6379 [(6324,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 2 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6380 [(6207,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 3 1)])],
  .comb 6381 [(6327,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 2)])],
  .comb 6382 [(6328,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub34 = true := by decide +kernel

def _p_Chart1_Step14_sub35 : List BankStep := [
  .comb 6383 [(6361,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])],
  .comb 6384 [(6278,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 2)])],
  .comb 6385 [(6281,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 2)])],
  .comb 6386 [(6331,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub35 = true := by decide +kernel

def _p_Chart1_Step14_sub36 : List BankStep := [
  .comb 6387 [(6332,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 3 1)])],
  .comb 6388 [(6333,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5206,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 2 2 1 3 1)])],
  .comb 6389 [(6197,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 3 1)])],
  .comb 6390 [(6199,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub36 = true := by decide +kernel

def _p_Chart1_Step14_sub37 : List BankStep := [
  .comb 6391 [(6200,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6392 [(6203,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6393 [(6375,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6394 [(6320,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub37 = true := by decide +kernel

def _p_Chart1_Step14_sub38 : List BankStep := [
  .comb 6395 [(5847,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 2 2)])],
  .comb 6396 [(5905,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 1)])],
  .comb 6397 [(6211,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6398 [(6214,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub38 = true := by decide +kernel

def _p_Chart1_Step14_sub39 : List BankStep := [
  .comb 6399 [(6215,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 3 1)])],
  .comb 6400 [(6131,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 2 2)])],
  .comb 6401 [(6129,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 2 1 1 2 1)])],
  .comb 6402 [(6218,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub39 = true := by decide +kernel

def _p_Chart1_Step14_sub40 : List BankStep := [
  .comb 6403 [(5489,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6404 [(5999,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 3 1)])],
  .comb 6405 [(6299,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 2 2)])],
  .comb 6406 [(4525,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub40 = true := by decide +kernel

def _p_Chart1_Step14_sub41 : List BankStep := [
  .comb 6407 [(6224,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 1 3 2)])],
  .comb 6408 [(6226,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 2 1 1 3 1)])],
  .comb 6409 [(6227,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 2 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 2)])],
  .comb 6410 [(6225,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub41 = true := by decide +kernel

def _p_Chart1_Step14_sub42 : List BankStep := [
  .comb 6411 [(5874,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6412 [(5992,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6413 [(6196,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 1)])],
  .comb 6414 [(6235,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub42 = true := by decide +kernel

def _p_Chart1_Step14_sub43 : List BankStep := [
  .comb 6415 [(6236,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6416 [(6237,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])],
  .comb 6417 [(6234,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 1 3 1)])],
  .comb 6418 [(6238,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub43 = true := by decide +kernel

def _p_Chart1_Step14_sub44 : List BankStep := [
  .comb 6419 [(6239,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6420 [(6240,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6421 [(6241,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])],
  .comb 6422 [(6242,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 3 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub44 = true := by decide +kernel

def _p_Chart1_Step14_sub45 : List BankStep := [
  .comb 6423 [(6243,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6424 [(6244,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6425 [(6245,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 1)])],
  .comb 6426 [(6246,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub45 = true := by decide +kernel

def _p_Chart1_Step14_sub46 : List BankStep := [
  .comb 6427 [(6247,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6428 [(6248,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6429 [(6358,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6430 [(6250,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub46 = true := by decide +kernel

def _p_Chart1_Step14_sub47 : List BankStep := [
  .comb 6431 [(6357,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 1)])],
  .comb 6432 [(6251,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6433 [(6253,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 3 2),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 3 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 1 3 2)])],
  .comb 6434 [(6374,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub47 = true := by decide +kernel

def _p_Chart1_Step14_sub48 : List BankStep := [
  .comb 6435 [(6255,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6436 [(6290,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 1 2 2)])],
  .comb 6437 [(6257,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 2 1)])],
  .comb 6438 [(6165,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub48 = true := by decide +kernel

def _p_Chart1_Step14_sub49 : List BankStep := [
  .comb 6439 [(6166,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 2 1 1)])],
  .comb 6440 [(6258,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 3 2)])],
  .comb 6441 [(6259,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 3 1)])],
  .comb 6442 [(6191,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub49 = true := by decide +kernel

def _p_Chart1_Step14_sub50 : List BankStep := [
  .comb 6443 [(6262,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6444 [(6323,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6445 [(6378,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 2)])],
  .comb 6446 [(6285,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub50 = true := by decide +kernel

def _p_Chart1_Step14_sub51 : List BankStep := [
  .comb 6447 [(6298,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 1 1)])],
  .comb 6448 [(6267,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6449 [(6270,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 2 3 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6450 [(6272,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub51 = true := by decide +kernel

def _p_Chart1_Step14_sub52 : List BankStep := [
  .comb 6451 [(6273,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2)])],
  .comb 6452 [(6274,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 2)])],
  .comb 6453 [(6181,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])],
  .comb 6454 [(6275,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub52 = true := by decide +kernel

def _p_Chart1_Step14_sub53 : List BankStep := [
  .comb 6455 [(6276,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 2 2 1 3 1)])],
  .comb 6456 [(6277,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 2)])],
  .comb 6457 [(6384,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 2 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 3)])],
  .comb 6458 [(6185,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 3 1 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 2 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub53 = true := by decide +kernel

def _p_Chart1_Step14_sub54 : List BankStep := [
  .comb 6459 [(6306,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 3)])],
  .comb 6460 [(6307,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 3 2 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 2)])],
  .comb 6461 [(6385,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 3)])],
  .comb 6462 [(6282,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub54 = true := by decide +kernel

def _p_Chart1_Step14_sub55 : List BankStep := [
  .comb 6463 [(6309,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 3)])],
  .comb 6464 [(6351,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 3 1 1)])],
  .comb 6465 [(5669,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(4481,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 2)])],
  .comb 6466 [(6231,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6111,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub55 = true := by decide +kernel

def _p_Chart1_Step14_sub56 : List BankStep := [
  .divGuard 6467 6466 1,
  .comb 6468 [(6389,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6469 [(5901,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 2 1)])],
  .divGuard 6470 6469 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub56 = true := by decide +kernel

def _p_Chart1_Step14_sub57 : List BankStep := [
  .comb 6471 [(6390,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6472 [(6391,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])],
  .comb 6473 [(6392,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6474 [(6393,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub57 = true := by decide +kernel

def _p_Chart1_Step14_sub58 : List BankStep := [
  .comb 6475 [(6394,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 2 2)])],
  .comb 6476 [(6395,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 2 3)])],
  .comb 6477 [(6396,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])],
  .comb 6478 [(6210,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub58 = true := by decide +kernel

def _p_Chart1_Step14_sub59 : List BankStep := [
  .comb 6479 [(6397,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6480 [(5758,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 1 2)])],
  .comb 6481 [(6398,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 3 3 1)])],
  .comb 6482 [(6399,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub59 = true := by decide +kernel

def _p_Chart1_Step14_sub60 : List BankStep := [
  .comb 6483 [(6402,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1)])],
  .comb 6484 [(6400,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 2 3)])],
  .comb 6485 [(6401,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 2 1 1 2 2)])],
  .comb 6486 [(6291,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub60 = true := by decide +kernel

def _p_Chart1_Step14_sub61 : List BankStep := [
  .comb 6487 [(6403,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 3 3 1)])],
  .comb 6488 [(6404,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 1 3 1)])],
  .comb 6489 [(6293,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 2 3 1)])],
  .comb 6490 [(6295,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub61 = true := by decide +kernel

def _p_Chart1_Step14_sub62 : List BankStep := [
  .comb 6491 [(6405,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 2 3)])],
  .comb 6492 [(5449,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 2 1)])],
  .comb 6493 [(4526,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 2 1 1 2 1)])],
  .comb 6494 [(6407,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub62 = true := by decide +kernel

def _p_Chart1_Step14_sub63 : List BankStep := [
  .comb 6495 [(6410,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 2)])],
  .comb 6496 [(6408,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 1)])],
  .comb 6497 [(6409,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 2 2),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 3)])],
  .comb 6498 [(6308,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 2 3 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub63 = true := by decide +kernel

def _p_Chart1_Step14_sub64 : List BankStep := [
  .comb 6499 [(6411,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])],
  .comb 6500 [(6412,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6501 [(6413,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 1 2 1)])],
  .comb 6502 [(6417,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub64 = true := by decide +kernel

def _p_Chart1_Step14_sub65 : List BankStep := [
  .comb 6503 [(6414,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])],
  .comb 6504 [(6415,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6505 [(6416,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 2 2)])],
  .comb 6506 [(6449,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub65 = true := by decide +kernel

def _p_Chart1_Step14_sub66 : List BankStep := [
  .comb 6507 [(6418,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6508 [(6419,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6509 [(6420,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6510 [(6421,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub66 = true := by decide +kernel

def _p_Chart1_Step14_sub67 : List BankStep := [
  .comb 6511 [(6422,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])],
  .comb 6512 [(6423,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])],
  .comb 6513 [(6424,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 3 3 1)])],
  .comb 6514 [(6425,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub67 = true := by decide +kernel

def _p_Chart1_Step14_sub68 : List BankStep := [
  .comb 6515 [(6426,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2)])],
  .comb 6516 [(6427,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 3 3 1)])],
  .comb 6517 [(6428,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])],
  .comb 6518 [(6365,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub68 = true := by decide +kernel

def _p_Chart1_Step14_sub69 : List BankStep := [
  .comb 6519 [(6429,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])],
  .comb 6520 [(6430,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2)])],
  .comb 6521 [(6431,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])],
  .comb 6522 [(6432,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub69 = true := by decide +kernel

def _p_Chart1_Step14_sub70 : List BankStep := [
  .comb 6523 [(6433,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 3 2 1 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 2 3 2)])],
  .comb 6524 [(6434,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 2)])],
  .comb 6525 [(6435,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 3 3 1)])],
  .comb 6526 [(6436,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub70 = true := by decide +kernel

def _p_Chart1_Step14_sub71 : List BankStep := [
  .comb 6527 [(6437,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 2 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 3 1)])],
  .comb 6528 [(6438,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 2 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 2 1)])],
  .comb 6529 [(6439,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 2 1 1 2 1)])],
  .comb 6530 [(6440,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub71 = true := by decide +kernel

def _p_Chart1_Step14_sub72 : List BankStep := [
  .comb 6531 [(6441,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 1 2 2 1 3 1)])],
  .comb 6532 [(6442,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6533 [(6445,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 2)])],
  .comb 6534 [(6443,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub72 = true := by decide +kernel

def _p_Chart1_Step14_sub73 : List BankStep := [
  .comb 6535 [(6444,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6536 [(6446,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 2 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])],
  .comb 6537 [(6448,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6538 [(6447,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub73 = true := by decide +kernel

def _p_Chart1_Step14_sub74 : List BankStep := [
  .comb 6539 [(6450,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])],
  .comb 6540 [(6451,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 3 3 2)])],
  .comb 6541 [(6452,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 2)])],
  .comb 6542 [(6453,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub74 = true := by decide +kernel

def _p_Chart1_Step14_sub75 : List BankStep := [
  .comb 6543 [(5474,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 1)])],
  .comb 6544 [(6454,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 1 (_p_Chart1_Step14_m4 0 2 1 1 2 3 3 1)])],
  .comb 6545 [(6455,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 2 2 2 3 1)])],
  .comb 6546 [(6302,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub75 = true := by decide +kernel

def _p_Chart1_Step14_sub76 : List BankStep := [
  .comb 6547 [(6364,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 1)])],
  .comb 6548 [(6304,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 2 1 2 2 1 3 1)])],
  .comb 6549 [(6456,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 2 3 2)])],
  .comb 6550 [(6457,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 3 3 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub76 = true := by decide +kernel

def _p_Chart1_Step14_sub77 : List BankStep := [
  .comb 6551 [(6458,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 3 1 1 2 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 2 1 2 2 1),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 2 1 1)])],
  .comb 6552 [(6459,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 3),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 4),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6553 [(6460,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 3 2 2),_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 2 2 3),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 2 1)])],
  .comb 6554 [(6461,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub77 = true := by decide +kernel

def _p_Chart1_Step14_sub78 : List BankStep := [
  .comb 6555 [(6462,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 2 2 1 3 2)])],
  .comb 6556 [(6463,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 4),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 2 3 1)])],
  .comb 6557 [(6464,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 3 1 1 2 1),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 2 1 1)])],
  .comb 6558 [(6465,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub78 = true := by decide +kernel

def _p_Chart1_Step14_sub79 : List BankStep := [
  .comb 6559 [(4482,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5902,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 2 1)])],
  .comb 6560 [(6354,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6120,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6561 [(6339,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5840,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .divGuard 6562 6561 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub79 = true := by decide +kernel

def _p_Chart1_Step14_sub80 : List BankStep := [
  .comb 6563 [(5988,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6562,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6564 [(6362,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6562,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 1 2 1)])],
  .comb 6565 [(5954,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6562,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 1 1 2 1)])],
  .comb 6566 [(6369,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6562,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub80 = true := by decide +kernel

def _p_Chart1_Step14_sub81 : List BankStep := [
  .comb 6567 [(6382,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6562,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 2 1 3 1)])],
  .comb 6568 [(6205,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6467,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 2 1)])],
  .divGuard 6569 6568 3,
  .comb 6570 [(6206,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6467,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub81 = true := by decide +kernel

def _p_Chart1_Step14_sub82 : List BankStep := [
  .divGuard 6571 6570 3,
  .comb 6572 [(6352,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6569,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6573 [(6571,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6569,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0])],
  .comb 6574 [(6560,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(6356,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub82 = true := by decide +kernel

def _p_Chart1_Step14_sub83 : List BankStep := [
  .comb 6575 [(6554,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5642,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6576 [(6575,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5674,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 2 1 3 1)])],
  .comb 6577 [(6322,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5539,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0])],
  .comb 6578 [(6524,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5627,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub83 = true := by decide +kernel

def _p_Chart1_Step14_sub84 : List BankStep := [
  .comb 6579 [(6526,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5731,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6580 [(6529,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5918,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0])],
  .comb 6581 [(5708,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(6294,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])],
  .comb 6582 [(6581,[_p_Chart1_Step14_tP 1 _p_Chart1_Step14_m0]),(5774,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub84 = true := by decide +kernel

def _p_Chart1_Step14_sub85 : List BankStep := [
  .comb 6583 [(6367,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 2 3 1)])],
  .comb 6584 [(6313,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 0 2 2 1)])],
  .comb 6585 [(5723,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 1)])],
  .comb 6586 [(6371,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub85 = true := by decide +kernel

def _p_Chart1_Step14_sub86 : List BankStep := [
  .comb 6587 [(6558,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 2 2)])],
  .comb 6588 [(6523,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 2),_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m2 1 2 3 2)])],
  .comb 6589 [(6486,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m4 0 1 1 1 2 1 3 1)])],
  .comb 6590 [(6527,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub86 = true := by decide +kernel

def _p_Chart1_Step14_sub87 : List BankStep := [
  .comb 6591 [(6531,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m2 0 1 3 1)])],
  .comb 6592 [(6319,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 0 2)])],
  .comb 6593 [(6009,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 1 3 2)])],
  .comb 6594 [(6488,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub87 = true := by decide +kernel

def _p_Chart1_Step14_sub88 : List BankStep := [
  .comb 6595 [(5640,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 2 1 1 2 1)])],
  .comb 6596 [(5641,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m3 0 1 1 1 2 2)])],
  .comb 6597 [(6222,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 1 1 2 2 1)])],
  .comb 6598 [(6296,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub88 = true := by decide +kernel

def _p_Chart1_Step14_sub89 : List BankStep := [
  .comb 6599 [(6537,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 1 1 2 1 3 1)])],
  .comb 6600 [(6121,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m1 0 1)])],
  .comb 6601 [(6297,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m3 0 2 2 1 3 1)])],
  .comb 6602 [(5615,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tN 0 (_p_Chart1_Step14_m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub89 = true := by decide +kernel

def _p_Chart1_Step14_sub90 : List BankStep := [
  .comb 6603 [(5662,[_p_Chart1_Step14_tN 0 _p_Chart1_Step14_m0]),(5900,[_p_Chart1_Step14_tP 1 (_p_Chart1_Step14_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step14_sub90 = true := by decide +kernel

def stepChunk14 : List BankStep := _p_Chart1_Step14_sub0 ++ _p_Chart1_Step14_sub1 ++ _p_Chart1_Step14_sub2 ++ _p_Chart1_Step14_sub3 ++ _p_Chart1_Step14_sub4 ++ _p_Chart1_Step14_sub5 ++ _p_Chart1_Step14_sub6 ++ _p_Chart1_Step14_sub7 ++ _p_Chart1_Step14_sub8 ++ _p_Chart1_Step14_sub9 ++ _p_Chart1_Step14_sub10 ++ _p_Chart1_Step14_sub11 ++ _p_Chart1_Step14_sub12 ++ _p_Chart1_Step14_sub13 ++ _p_Chart1_Step14_sub14 ++ _p_Chart1_Step14_sub15 ++ _p_Chart1_Step14_sub16 ++ _p_Chart1_Step14_sub17 ++ _p_Chart1_Step14_sub18 ++ _p_Chart1_Step14_sub19 ++ _p_Chart1_Step14_sub20 ++ _p_Chart1_Step14_sub21 ++ _p_Chart1_Step14_sub22 ++ _p_Chart1_Step14_sub23 ++ _p_Chart1_Step14_sub24 ++ _p_Chart1_Step14_sub25 ++ _p_Chart1_Step14_sub26 ++ _p_Chart1_Step14_sub27 ++ _p_Chart1_Step14_sub28 ++ _p_Chart1_Step14_sub29 ++ _p_Chart1_Step14_sub30 ++ _p_Chart1_Step14_sub31 ++ _p_Chart1_Step14_sub32 ++ _p_Chart1_Step14_sub33 ++ _p_Chart1_Step14_sub34 ++ _p_Chart1_Step14_sub35 ++ _p_Chart1_Step14_sub36 ++ _p_Chart1_Step14_sub37 ++ _p_Chart1_Step14_sub38 ++ _p_Chart1_Step14_sub39 ++ _p_Chart1_Step14_sub40 ++ _p_Chart1_Step14_sub41 ++ _p_Chart1_Step14_sub42 ++ _p_Chart1_Step14_sub43 ++ _p_Chart1_Step14_sub44 ++ _p_Chart1_Step14_sub45 ++ _p_Chart1_Step14_sub46 ++ _p_Chart1_Step14_sub47 ++ _p_Chart1_Step14_sub48 ++ _p_Chart1_Step14_sub49 ++ _p_Chart1_Step14_sub50 ++ _p_Chart1_Step14_sub51 ++ _p_Chart1_Step14_sub52 ++ _p_Chart1_Step14_sub53 ++ _p_Chart1_Step14_sub54 ++ _p_Chart1_Step14_sub55 ++ _p_Chart1_Step14_sub56 ++ _p_Chart1_Step14_sub57 ++ _p_Chart1_Step14_sub58 ++ _p_Chart1_Step14_sub59 ++ _p_Chart1_Step14_sub60 ++ _p_Chart1_Step14_sub61 ++ _p_Chart1_Step14_sub62 ++ _p_Chart1_Step14_sub63 ++ _p_Chart1_Step14_sub64 ++ _p_Chart1_Step14_sub65 ++ _p_Chart1_Step14_sub66 ++ _p_Chart1_Step14_sub67 ++ _p_Chart1_Step14_sub68 ++ _p_Chart1_Step14_sub69 ++ _p_Chart1_Step14_sub70 ++ _p_Chart1_Step14_sub71 ++ _p_Chart1_Step14_sub72 ++ _p_Chart1_Step14_sub73 ++ _p_Chart1_Step14_sub74 ++ _p_Chart1_Step14_sub75 ++ _p_Chart1_Step14_sub76 ++ _p_Chart1_Step14_sub77 ++ _p_Chart1_Step14_sub78 ++ _p_Chart1_Step14_sub79 ++ _p_Chart1_Step14_sub80 ++ _p_Chart1_Step14_sub81 ++ _p_Chart1_Step14_sub82 ++ _p_Chart1_Step14_sub83 ++ _p_Chart1_Step14_sub84 ++ _p_Chart1_Step14_sub85 ++ _p_Chart1_Step14_sub86 ++ _p_Chart1_Step14_sub87 ++ _p_Chart1_Step14_sub88 ++ _p_Chart1_Step14_sub89 ++ _p_Chart1_Step14_sub90

theorem step14_ok : checkStepChunk bank (deg3Guards 1) stepChunk14 = true := by
  unfold stepChunk14 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
