import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

private abbrev m0 : List (Nat × Nat) := []
private abbrev m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
private abbrev m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
private abbrev m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
private abbrev m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
private abbrev tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
private abbrev tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

private def sub0 : List BankStep := [
  .comb 6243 [(6155,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6244 [(6156,[tP 1 m0]),(2792,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6245 [(6157,[tP 1 m0]),(2792,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6246 [(3689,[tP 1 m0]),(2792,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 6247 [(3706,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6248 [(6158,[tP 1 m0]),(2792,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6249 [(6159,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6250 [(6161,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 6251 [(6163,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6252 [(6164,[tP 1 m0]),(2792,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6253 [(6066,[tP 1 m0]),(2792,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m2 1 3 3 2),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 6254 [(6080,[tP 1 m0]),(2792,[tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 6255 [(6081,[tP 1 m0]),(2792,[tN 0 (m2 2 2 3 1)])],
  .comb 6256 [(6087,[tP 1 m0]),(2792,[tN 0 (m2 1 1 2 2)])],
  .comb 6257 [(6088,[tP 1 m0]),(2792,[tN 0 (m2 1 2 2 1)])],
  .comb 6258 [(6069,[tP 1 m0]),(2792,[tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 6259 [(6070,[tP 1 m0]),(2792,[tN 0 (m2 1 2 3 1)])],
  .comb 6260 [(6189,[tP 1 m0]),(2792,[tN 0 (m2 2 1 3 1)])],
  .comb 6261 [(6169,[tP 1 m0]),(2792,[tN 0 (m2 0 1 3 2)])],
  .comb 6262 [(6170,[tP 1 m0]),(2792,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 6263 [(6171,[tP 1 m0]),(2792,[tP 1 (m2 0 1 3 1)])],
  .comb 6264 [(3292,[tP 1 m0]),(2792,[tN 0 (m2 0 1 3 1)])],
  .comb 6265 [(6172,[tP 1 m0]),(2792,[tP 1 (m2 0 1 1 1)])],
  .comb 6266 [(6175,[tP 1 m0]),(2792,[tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 6267 [(6192,[tP 1 m0]),(2792,[tP 1 (m2 2 1 3 1)])],
  .comb 6268 [(2896,[tP 1 m0]),(2792,[tP 1 (m2 0 1 1 1)])],
  .comb 6269 [(6174,[tP 1 m0]),(2792,[tN 0 (m2 0 1 1 2)])],
  .comb 6270 [(6149,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 6271 [(6177,[tP 1 m0]),(2792,[tN 0 (m3 0 2 1 1 2 2)])],
  .comb 6272 [(6178,[tP 1 m0]),(2792,[tP 1 (m3 0 1 1 2 2 2),tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6273 [(6179,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6274 [(6180,[tP 1 m0]),(2792,[tP 1 (m4 0 1 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 6275 [(6182,[tP 1 m0]),(2792,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 6276 [(6183,[tP 1 m0]),(2792,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 6277 [(6184,[tP 1 m0]),(2792,[tN 0 (m4 0 2 1 1 2 2 3 1),tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 6278 [(6072,[tP 1 m0]),(2792,[tN 0 (m2 2 2 3 2),tN 0 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 6279 [(6093,[tP 1 m0]),(2792,[tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])],
  .comb 6280 [(6095,[tP 1 m0]),(2792,[tP 1 (m2 1 3 2 1),tP 1 (m2 1 2 2 2)])],
  .comb 6281 [(6075,[tP 1 m0]),(2792,[tP 1 (m2 2 1 3 3)])],
  .comb 6282 [(6061,[tP 1 m0]),(2792,[tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 6283 [(6096,[tP 1 m0]),(2792,[tP 1 (m2 1 1 2 3)])],
  .comb 6284 [(6269,[tN 0 m0]),(6212,[tP 1 (m1 1 1)])],
  .divGuard 6285 6284 2,
  .comb 6286 [(6266,[tN 0 m0]),(6212,[tN 0 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .divGuard 6287 6286 2,
  .comb 6288 [(6268,[tN 0 m0]),(6212,[tN 0 m0])],
  .comb 6289 [(4545,[tP 1 m0]),(5403,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6290 [(6256,[tP 1 m0]),(5403,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 6291 [(6132,[tP 1 m0]),(5403,[tP 2 (m3 1 1 2 1 3 2)])],
  .comb 6292 [(6043,[tP 1 m0]),(5403,[tP 1 (m2 0 1 3 1)])],
  .comb 6293 [(5677,[tP 1 m0]),(5403,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6294 [(5661,[tP 1 m0]),(5403,[tP 1 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 6295 [(6133,[tP 1 m0]),(5403,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 6296 [(5676,[tP 1 m0]),(5403,[tN 0 (m1 3 1)])],
  .comb 6297 [(6134,[tP 1 m0]),(5403,[tN 1 (m3 0 1 2 1 3 2)])],
  .comb 6298 [(6288,[tP 1 m0]),(5403,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 6299 [(5867,[tP 1 m0]),(5403,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 6300 [(6135,[tP 1 m0]),(5403,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 6301 [(5523,[tP 1 m0]),(5403,[tN 0 (m1 3 1)])],
  .comb 6302 [(4585,[tP 1 m0]),(5403,[tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 6303 [(4597,[tP 1 m0]),(5403,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 6304 [(4568,[tP 1 m0]),(5403,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 6305 [(6208,[tP 1 m0]),(5403,[tN 0 (m1 1 1)])],
  .comb 6306 [(6279,[tP 1 m0]),(5403,[tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 6307 [(6280,[tP 1 m0]),(5403,[tN 0 (m2 1 2 2 1)])],
  .comb 6308 [(5691,[tP 1 m0]),(5403,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6309 [(6283,[tP 1 m0]),(5403,[tN 0 (m2 2 2 3 1)])],
  .comb 6310 [(6037,[tP 1 m0]),(5403,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 6311 [(5868,[tP 1 m0]),(5585,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6312 [(5722,[tP 1 m0]),(5585,[tN 0 (m2 2 2 3 1)])],
  .comb 6313 [(5853,[tP 1 m0]),(5585,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6314 [(5872,[tP 1 m0]),(5585,[tP 1 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 6315 [(5651,[tP 1 m0]),(5585,[tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6316 [(5886,[tP 1 m0]),(5585,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6317 [(6202,[tP 1 m0]),(5585,[tN 0 (m1 3 1)])],
  .comb 6318 [(5897,[tP 1 m0]),(5585,[tP 1 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 6319 [(5658,[tP 1 m0]),(5585,[tN 0 (m2 0 1 1 1)])],
  .comb 6320 [(5409,[tP 1 m0]),(5585,[tN 0 (m1 2 1)])],
  .comb 6321 [(6056,[tP 1 m0]),(5585,[tN 0 (m2 0 1 3 1)])],
  .comb 6322 [(6044,[tP 1 m0]),(5585,[tN 0 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 6323 [(6263,[tP 1 m0]),(5585,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6324 [(6005,[tP 1 m0]),(5585,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6325 [(5866,[tP 1 m0]),(5585,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 6326 [(6122,[tP 1 m0]),(5585,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 6327 [(5891,[tP 1 m0]),(5585,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6328 [(5889,[tP 1 m0]),(5585,[tN 0 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6329 [(5890,[tP 1 m0]),(5585,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6330 [(6310,[tP 1 m0]),(5585,[tN 0 (m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 6331 [(6045,[tP 1 m0]),(5585,[tN 0 (m2 0 1 3 2)])],
  .comb 6332 [(5995,[tP 1 m0]),(5585,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 6333 [(5997,[tP 1 m0]),(5585,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 6334 [(5879,[tP 1 m0]),(5585,[tN 0 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 6335 [(5880,[tP 1 m0]),(5585,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 6336 [(5208,[tP 1 m0]),(6015,[tN 0 (m1 0 1)])],
  .divGuard 6337 6336 3,
  .comb 6338 [(5883,[tP 1 m0]),(6337,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .divGuard 6339 6338 0,
  .comb 6340 [(4723,[tN 0 m0]),(4474,[tN 0 m0])],
  .comb 6341 [(5558,[tP 1 m0]),(5492,[tN 0 (m1 2 1)])],
  .divGuard 6342 6341 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 6343 [(5557,[tP 1 m0]),(5492,[tP 1 (m1 3 1)])],
  .divGuard 6344 6343 1,
  .comb 6345 [(5516,[tP 1 m0]),(6342,[tN 0 m0])],
  .comb 6346 [(6344,[tP 1 m0]),(6345,[tP 1 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 6347 [(6264,[tP 1 m0]),(3215,[tP 1 m0])],
  .comb 6348 [(6265,[tP 1 m0]),(3215,[tN 0 m0])],
  .comb 6349 [(6173,[tP 1 m0]),(3215,[tN 0 (m1 0 1)])],
  .divGuard 6350 6349 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 6351 [(6186,[tP 1 m0]),(4527,[tP 1 (m2 0 1 1 1)])],
  .comb 6352 [(6230,[tN 0 m0]),(5129,[tP 1 m0])],
  .comb 6353 [(6233,[tN 0 m0]),(6198,[tP 1 (m1 1 1)])],
  .divGuard 6354 6353 2
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 6355 [(6232,[tN 0 m0]),(6198,[tN 0 (m1 0 1)])],
  .divGuard 6356 6355 2,
  .comb 6357 [(6162,[tN 0 m0]),(6027,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6358 [(6160,[tN 0 m0]),(6027,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 6359 [(6025,[tN 0 m0]),(6027,[tN 0 (m1 1 1),tP 1 (m1 2 1)])],
  .comb 6360 [(5958,[tN 0 m0]),(6027,[tP 1 (m2 1 1 3 1)])],
  .comb 6361 [(6329,[tN 0 m0]),(6027,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6362 [(6316,[tN 0 m0]),(6027,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 6363 [(5885,[tN 0 m0]),(6027,[tP 1 (m2 2 1 3 1)])],
  .comb 6364 [(6303,[tN 0 m0]),(6027,[tN 0 (m3 0 1 1 1 2 1)])],
  .comb 6365 [(6289,[tN 0 m0]),(6027,[tN 0 (m2 1 1 2 1)])],
  .comb 6366 [(5852,[tN 0 m0]),(5206,[tP 1 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 6367 [(6311,[tN 0 m0]),(5206,[tP 1 (m2 0 1 1 2)])],
  .comb 6368 [(6312,[tN 0 m0]),(5206,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6369 [(5884,[tN 0 m0]),(5206,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6370 [(6363,[tN 0 m0]),(5206,[tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 6371 [(6315,[tN 0 m0]),(5206,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6372 [(5862,[tN 0 m0]),(5206,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 6373 [(5863,[tN 0 m0]),(5206,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6374 [(6254,[tN 0 m0]),(5206,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 6375 [(5495,[tN 0 m0]),(5206,[tN 0 (m1 1 1)])],
  .comb 6376 [(6055,[tN 0 m0]),(5206,[tN 0 (m2 0 1 3 1)])],
  .comb 6377 [(6118,[tN 0 m0]),(5206,[tP 1 (m1 0 1)])],
  .comb 6378 [(6261,[tN 0 m0]),(5206,[tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 6379 [(6324,[tN 0 m0]),(5206,[tP 2 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6380 [(6207,[tN 0 m0]),(5206,[tP 1 (m1 3 1)])],
  .comb 6381 [(6327,[tN 0 m0]),(5206,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6382 [(6328,[tN 0 m0]),(5206,[tN 0 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 6383 [(6361,[tN 0 m0]),(5206,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 6384 [(6278,[tN 0 m0]),(5206,[tP 1 (m2 2 1 3 2)])],
  .comb 6385 [(6281,[tN 0 m0]),(5206,[tN 0 (m2 2 1 3 2)])],
  .comb 6386 [(6331,[tN 0 m0]),(5206,[tN 0 (m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 6387 [(6332,[tN 0 m0]),(5206,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 6388 [(6333,[tN 0 m0]),(5206,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 6389 [(6197,[tP 1 m0]),(4481,[tP 1 (m1 3 1)])],
  .comb 6390 [(6199,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 6391 [(6200,[tP 1 m0]),(4481,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6392 [(6203,[tP 1 m0]),(4481,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 6393 [(6375,[tP 1 m0]),(4481,[tN 0 (m2 2 1 3 1)])],
  .comb 6394 [(6320,[tP 1 m0]),(4481,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 6395 [(5847,[tP 1 m0]),(4481,[tP 1 (m1 2 2)])],
  .comb 6396 [(5905,[tP 1 m0]),(4481,[tP 1 (m2 0 1 1 1)])],
  .comb 6397 [(6211,[tP 1 m0]),(4481,[tP 1 (m2 0 1 3 1)])],
  .comb 6398 [(6214,[tP 1 m0]),(4481,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 6399 [(6215,[tP 1 m0]),(4481,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 6400 [(6131,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 6401 [(6129,[tP 1 m0]),(4481,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 6402 [(6218,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 6403 [(5489,[tP 1 m0]),(4481,[tP 1 (m2 2 2 3 1)])],
  .comb 6404 [(5999,[tP 1 m0]),(4481,[tP 1 (m2 1 2 3 1)])],
  .comb 6405 [(6299,[tP 1 m0]),(4481,[tP 1 (m2 0 1 2 2)])],
  .comb 6406 [(4525,[tP 1 m0]),(4481,[tP 1 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 6407 [(6224,[tP 1 m0]),(4481,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 6408 [(6226,[tP 1 m0]),(4481,[tN 0 (m3 0 2 1 1 3 1)])],
  .comb 6409 [(6227,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2)])],
  .comb 6410 [(6225,[tP 1 m0]),(4481,[tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 6411 [(5874,[tP 1 m0]),(4481,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 6412 [(5992,[tP 1 m0]),(4481,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 6413 [(6196,[tP 1 m0]),(4481,[tN 0 (m1 1 1)])],
  .comb 6414 [(6235,[tP 1 m0]),(4481,[tN 0 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 6415 [(6236,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6416 [(6237,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6417 [(6234,[tP 1 m0]),(4481,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6418 [(6238,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 6419 [(6239,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6420 [(6240,[tP 1 m0]),(4481,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6421 [(6241,[tP 1 m0]),(4481,[tN 0 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 6422 [(6242,[tP 1 m0]),(4481,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 6423 [(6243,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6424 [(6244,[tP 1 m0]),(4481,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6425 [(6245,[tP 1 m0]),(4481,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6426 [(6246,[tP 1 m0]),(4481,[tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 6427 [(6247,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6428 [(6248,[tP 1 m0]),(4481,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6429 [(6358,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6430 [(6250,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 6431 [(6357,[tP 1 m0]),(4481,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6432 [(6251,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6433 [(6253,[tP 1 m0]),(4481,[tN 0 (m3 0 1 1 2 3 2),tN 0 (m4 0 1 1 1 2 1 3 2),tP 1 (m2 1 3 3 2),tP 1 (m3 1 2 2 1 3 2)])],
  .comb 6434 [(6374,[tP 1 m0]),(4481,[tN 0 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 6435 [(6255,[tP 1 m0]),(4481,[tN 0 (m2 2 2 3 1)])],
  .comb 6436 [(6290,[tP 1 m0]),(4481,[tN 0 (m2 1 1 2 2)])],
  .comb 6437 [(6257,[tP 1 m0]),(4481,[tN 0 (m2 1 2 2 1)])],
  .comb 6438 [(6165,[tP 1 m0]),(4481,[tP 1 (m2 0 1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 6439 [(6166,[tP 1 m0]),(4481,[tP 1 (m2 0 2 1 1)])],
  .comb 6440 [(6258,[tP 1 m0]),(4481,[tP 1 (m2 1 1 3 2)])],
  .comb 6441 [(6259,[tP 1 m0]),(4481,[tN 0 (m2 1 2 3 1)])],
  .comb 6442 [(6191,[tP 1 m0]),(4481,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 6443 [(6262,[tP 1 m0]),(4481,[tP 1 (m2 0 1 3 1)])],
  .comb 6444 [(6323,[tP 1 m0]),(4481,[tP 1 (m2 0 1 3 1)])],
  .comb 6445 [(6378,[tP 1 m0]),(4481,[tP 1 (m2 0 1 3 2)])],
  .comb 6446 [(6285,[tP 1 m0]),(4481,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 6447 [(6298,[tP 1 m0]),(4481,[tN 0 (m2 0 1 1 1)])],
  .comb 6448 [(6267,[tP 1 m0]),(4481,[tP 1 (m2 2 1 3 1)])],
  .comb 6449 [(6270,[tP 1 m0]),(4481,[tN 0 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6450 [(6272,[tP 1 m0]),(4481,[tN 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 6451 [(6273,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6452 [(6274,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 6453 [(6181,[tP 1 m0]),(4481,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6454 [(6275,[tP 1 m0]),(4481,[tN 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 6455 [(6276,[tP 1 m0]),(4481,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 6456 [(6277,[tP 1 m0]),(4481,[tN 0 (m4 0 2 1 1 2 1 3 2)])],
  .comb 6457 [(6384,[tP 1 m0]),(4481,[tP 1 (m2 2 2 3 2),tP 1 (m2 2 1 3 3)])],
  .comb 6458 [(6185,[tP 1 m0]),(4481,[tN 0 (m2 0 3 1 1),tN 0 (m2 0 2 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 6459 [(6306,[tP 1 m0]),(4481,[tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])],
  .comb 6460 [(6307,[tP 1 m0]),(4481,[tP 1 (m2 1 3 2 1),tP 1 (m2 1 2 2 2)])],
  .comb 6461 [(6385,[tP 1 m0]),(4481,[tN 0 (m2 2 1 3 3)])],
  .comb 6462 [(6282,[tP 1 m0]),(4481,[tP 1 (m2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 6463 [(6309,[tP 1 m0]),(4481,[tP 1 (m2 1 1 2 3)])],
  .comb 6464 [(6351,[tP 1 m0]),(4481,[tP 1 (m2 0 3 1 1)])],
  .comb 6465 [(5669,[tP 1 m0]),(4481,[tN 0 (m1 1 2)])],
  .comb 6466 [(6231,[tN 0 m0]),(6111,[tN 0 (m1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .divGuard 6467 6466 1,
  .comb 6468 [(6389,[tP 1 m0]),(5902,[tP 1 (m2 2 1 3 1)])],
  .comb 6469 [(5901,[tP 1 m0]),(5902,[tP 1 (m1 2 1)])],
  .divGuard 6470 6469 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 6471 [(6390,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6472 [(6391,[tP 1 m0]),(5902,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 6473 [(6392,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6474 [(6393,[tP 1 m0]),(5902,[tN 0 (m2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 6475 [(6394,[tP 1 m0]),(5902,[tP 1 (m2 0 1 2 2)])],
  .comb 6476 [(6395,[tP 1 m0]),(5902,[tP 1 (m1 2 3)])],
  .comb 6477 [(6396,[tP 1 m0]),(5902,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 6478 [(6210,[tP 1 m0]),(5902,[tP 1 (m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 6479 [(6397,[tP 1 m0]),(5902,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6480 [(5758,[tP 1 m0]),(5902,[tN 0 (m2 0 1 1 2)])],
  .comb 6481 [(6398,[tP 1 m0]),(5902,[tP 1 (m3 0 1 2 3 3 1)])],
  .comb 6482 [(6399,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 6483 [(6402,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 6484 [(6400,[tP 1 m0]),(5902,[tP 1 (m3 0 1 1 1 2 3)])],
  .comb 6485 [(6401,[tP 1 m0]),(5902,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 6486 [(6291,[tP 1 m0]),(5902,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 6487 [(6403,[tP 1 m0]),(5902,[tP 1 (m2 2 3 3 1)])],
  .comb 6488 [(6404,[tP 1 m0]),(5902,[tP 1 (m3 1 2 2 1 3 1)])],
  .comb 6489 [(6293,[tP 1 m0]),(5902,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 6490 [(6295,[tP 1 m0]),(5902,[tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 6491 [(6405,[tP 1 m0]),(5902,[tP 1 (m2 0 1 2 3)])],
  .comb 6492 [(5449,[tP 1 m0]),(5902,[tP 1 (m1 2 1)])],
  .comb 6493 [(4526,[tP 1 m0]),(5902,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 6494 [(6407,[tP 1 m0]),(5902,[tN 0 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 6495 [(6410,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 6496 [(6408,[tP 1 m0]),(5902,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 6497 [(6409,[tP 1 m0]),(5902,[tP 1 (m3 0 1 1 2 2 2),tN 0 (m3 0 1 1 1 2 3)])],
  .comb 6498 [(6308,[tP 1 m0]),(5902,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 6499 [(6411,[tP 1 m0]),(5902,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 6500 [(6412,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6501 [(6413,[tP 1 m0]),(5902,[tN 0 (m2 1 1 2 1)])],
  .comb 6502 [(6417,[tP 1 m0]),(5902,[tP 1 (m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 6503 [(6414,[tP 1 m0]),(5902,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 6504 [(6415,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6505 [(6416,[tP 1 m0]),(5902,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 6506 [(6449,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 6507 [(6418,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6508 [(6419,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6509 [(6420,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6510 [(6421,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 6511 [(6422,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 6512 [(6423,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6513 [(6424,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 6514 [(6425,[tP 1 m0]),(5902,[tN 0 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 6515 [(6426,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6516 [(6427,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 3 3 1)])],
  .comb 6517 [(6428,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6518 [(6365,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 6519 [(6429,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6520 [(6430,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 6521 [(6431,[tP 1 m0]),(5902,[tN 0 (m4 0 2 1 1 2 2 3 1)])],
  .comb 6522 [(6432,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 6523 [(6433,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 2),tP 1 (m3 1 3 2 1 3 2),tP 1 (m3 1 2 2 2 3 2)])],
  .comb 6524 [(6434,[tP 1 m0]),(5902,[tN 0 (m2 2 2 3 2)])],
  .comb 6525 [(6435,[tP 1 m0]),(5902,[tN 0 (m2 2 3 3 1)])],
  .comb 6526 [(6436,[tP 1 m0]),(5902,[tN 0 (m2 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 6527 [(6437,[tP 1 m0]),(5902,[tN 0 (m2 1 2 2 2),tP 1 (m2 1 1 3 1)])],
  .comb 6528 [(6438,[tP 1 m0]),(5902,[tP 1 (m3 0 1 1 2 2 1),tN 0 (m2 0 1 2 1)])],
  .comb 6529 [(6439,[tP 1 m0]),(5902,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 6530 [(6440,[tP 1 m0]),(5902,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 6531 [(6441,[tP 1 m0]),(5902,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 6532 [(6442,[tP 1 m0]),(5902,[tN 0 (m2 2 2 3 1)])],
  .comb 6533 [(6445,[tP 1 m0]),(5902,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 6534 [(6443,[tP 1 m0]),(5902,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 6535 [(6444,[tP 1 m0]),(5902,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6536 [(6446,[tP 1 m0]),(5902,[tP 2 (m3 0 1 1 1 2 1)])],
  .comb 6537 [(6448,[tP 1 m0]),(5902,[tP 1 (m2 2 2 3 1)])],
  .comb 6538 [(6447,[tP 1 m0]),(5902,[tN 0 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 6539 [(6450,[tP 1 m0]),(5902,[tN 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 6540 [(6451,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 6541 [(6452,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 6542 [(6453,[tP 1 m0]),(5902,[tP 1 (m4 0 1 1 2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 6543 [(5474,[tP 1 m0]),(5902,[tP 1 (m2 1 1 2 1)])],
  .comb 6544 [(6454,[tP 1 m0]),(5902,[tN 1 (m4 0 2 1 1 2 3 3 1)])],
  .comb 6545 [(6455,[tP 1 m0]),(5902,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 6546 [(6302,[tP 1 m0]),(5902,[tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 6547 [(6364,[tP 1 m0]),(5902,[tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 6548 [(6304,[tP 1 m0]),(5902,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 6549 [(6456,[tP 1 m0]),(5902,[tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 6550 [(6457,[tP 1 m0]),(5902,[tP 1 (m2 2 3 3 2),tP 1 (m2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 6551 [(6458,[tP 1 m0]),(5902,[tN 0 (m3 0 3 1 1 2 1),tN 0 (m3 0 2 1 2 2 1),tP 1 (m2 0 2 1 1)])],
  .comb 6552 [(6459,[tP 1 m0]),(5902,[tP 1 (m2 1 2 2 3),tP 1 (m2 1 1 2 4),tN 0 (m2 2 2 3 1)])],
  .comb 6553 [(6460,[tP 1 m0]),(5902,[tP 1 (m2 1 3 2 2),tP 1 (m2 1 2 2 3),tN 0 (m2 1 2 2 1)])],
  .comb 6554 [(6461,[tP 1 m0]),(5902,[tN 0 (m2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 6555 [(6462,[tP 1 m0]),(5902,[tP 1 (m3 1 2 2 1 3 2)])],
  .comb 6556 [(6463,[tP 1 m0]),(5902,[tP 1 (m2 1 1 2 4),tN 0 (m2 2 2 3 1)])],
  .comb 6557 [(6464,[tP 1 m0]),(5902,[tP 1 (m3 0 3 1 1 2 1),tN 0 (m2 0 2 1 1)])],
  .comb 6558 [(6465,[tP 1 m0]),(5902,[tN 0 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 6559 [(4482,[tP 1 m0]),(5902,[tN 0 (m2 0 1 2 1)])],
  .comb 6560 [(6354,[tN 0 m0]),(6120,[tN 0 m0])],
  .comb 6561 [(6339,[tP 1 m0]),(5840,[tN 0 m0])],
  .divGuard 6562 6561 1
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 6563 [(5988,[tN 0 m0]),(6562,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 6564 [(6362,[tN 0 m0]),(6562,[tN 0 (m2 0 1 2 1)])],
  .comb 6565 [(5954,[tN 0 m0]),(6562,[tP 1 (m2 1 1 2 1)])],
  .comb 6566 [(6369,[tN 0 m0]),(6562,[tN 0 (m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 6567 [(6382,[tN 0 m0]),(6562,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 6568 [(6205,[tN 0 m0]),(6467,[tN 0 (m1 2 1)])],
  .divGuard 6569 6568 3,
  .comb 6570 [(6206,[tN 0 m0]),(6467,[tN 0 (m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .divGuard 6571 6570 3,
  .comb 6572 [(6352,[tN 0 m0]),(6569,[tN 0 m0])],
  .comb 6573 [(6571,[tN 0 m0]),(6569,[tP 1 m0])],
  .comb 6574 [(6560,[tN 0 m0]),(6356,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 6575 [(6554,[tP 1 m0]),(5642,[tN 0 (m2 2 1 3 1)])],
  .comb 6576 [(6575,[tP 1 m0]),(5674,[tN 0 (m2 2 1 3 1)])],
  .comb 6577 [(6322,[tP 1 m0]),(5539,[tP 1 m0])],
  .comb 6578 [(6524,[tN 0 m0]),(5627,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 6579 [(6526,[tP 1 m0]),(5731,[tN 0 m0])],
  .comb 6580 [(6529,[tP 1 m0]),(5918,[tP 1 m0])],
  .comb 6581 [(5708,[tP 1 m0]),(6294,[tN 0 m0])],
  .comb 6582 [(6581,[tP 1 m0]),(5774,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 6583 [(6367,[tN 0 m0]),(5900,[tP 1 (m2 0 2 3 1)])],
  .comb 6584 [(6313,[tN 0 m0]),(5900,[tN 0 (m2 0 2 2 1)])],
  .comb 6585 [(5723,[tN 0 m0]),(5900,[tP 1 (m3 0 1 1 1 3 1)])],
  .comb 6586 [(6371,[tN 0 m0]),(5900,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 6587 [(6558,[tN 0 m0]),(5900,[tP 1 (m2 0 1 2 2)])],
  .comb 6588 [(6523,[tN 0 m0]),(5900,[tP 1 (m3 0 1 1 1 3 2),tN 0 (m2 1 2 3 2)])],
  .comb 6589 [(6486,[tN 0 m0]),(5900,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 6590 [(6527,[tN 0 m0]),(5900,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 6591 [(6531,[tN 0 m0]),(5900,[tP 1 (m2 0 1 3 1)])],
  .comb 6592 [(6319,[tN 0 m0]),(5900,[tP 1 (m1 0 2)])],
  .comb 6593 [(6009,[tN 0 m0]),(5900,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 6594 [(6488,[tN 0 m0]),(5900,[tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 6595 [(5640,[tN 0 m0]),(5900,[tN 0 (m3 0 2 1 1 2 1)])],
  .comb 6596 [(5641,[tN 0 m0]),(5900,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 6597 [(6222,[tN 0 m0]),(5900,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 6598 [(6296,[tN 0 m0]),(5900,[tP 1 (m1 0 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 6599 [(6537,[tN 0 m0]),(5900,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 6600 [(6121,[tN 0 m0]),(5900,[tP 1 (m1 0 1)])],
  .comb 6601 [(6297,[tN 0 m0]),(5900,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 6602 [(5615,[tN 0 m0]),(5900,[tN 0 (m1 0 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 6603 [(5662,[tN 0 m0]),(5900,[tP 1 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

def stepChunk14 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90

theorem step14_ok : checkStepChunk bank (deg3Guards 1) stepChunk14 = true := by
  unfold stepChunk14 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
