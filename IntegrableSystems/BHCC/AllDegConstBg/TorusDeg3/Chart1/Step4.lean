module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart1_Step4_m0 : List (Nat × Nat) := []
abbrev _p_Chart1_Step4_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart1_Step4_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart1_Step4_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart1_Step4_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart1_Step4_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart1_Step4_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart1_Step4_sub0 : List BankStep := [
  .comb 2243 [(2197,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 3 1)])],
  .comb 2244 [(2096,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 1)])],
  .comb 2245 [(2139,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 2 2 2 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 2)])],
  .comb 2246 [(2202,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub0 = true := by decide +kernel

def _p_Chart1_Step4_sub1 : List BankStep := [
  .comb 2247 [(2203,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])],
  .comb 2248 [(2204,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 1 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m1 1 2)])],
  .comb 2249 [(2152,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 2)])],
  .comb 2250 [(2153,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub1 = true := by decide +kernel

def _p_Chart1_Step4_sub2 : List BankStep := [
  .comb 2251 [(2206,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m1 1 2)])],
  .comb 2252 [(2101,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 2 1)])],
  .comb 2253 [(2209,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 1 1)])],
  .comb 2254 [(1891,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub2 = true := by decide +kernel

def _p_Chart1_Step4_sub3 : List BankStep := [
  .comb 2255 [(1823,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 3 1)])],
  .comb 2256 [(1588,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 1 3 1)])],
  .comb 2257 [(911,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 2 1)])],
  .comb 2258 [(915,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub3 = true := by decide +kernel

def _p_Chart1_Step4_sub4 : List BankStep := [
  .comb 2259 [(1662,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 2 3 1)])],
  .comb 2260 [(2173,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 1 3 2)])],
  .comb 2261 [(2177,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 3 2)])],
  .comb 2262 [(2222,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(682,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub4 = true := by decide +kernel

def _p_Chart1_Step4_sub5 : List BankStep := [
  .comb 2263 [(1896,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 1)])],
  .comb 2264 [(1897,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 1)])],
  .comb 2265 [(944,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2266 [(963,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub5 = true := by decide +kernel

def _p_Chart1_Step4_sub6 : List BankStep := [
  .comb 2267 [(1256,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2268 [(1615,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])],
  .comb 2269 [(1804,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 3 1)])],
  .comb 2270 [(1551,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub6 = true := by decide +kernel

def _p_Chart1_Step4_sub7 : List BankStep := [
  .comb 2271 [(1262,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 1 3 2)])],
  .comb 2272 [(1931,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 1)])],
  .comb 2273 [(2231,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 1 1)])],
  .comb 2274 [(1616,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub7 = true := by decide +kernel

def _p_Chart1_Step4_sub8 : List BankStep := [
  .comb 2275 [(1806,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m1 3 2)])],
  .comb 2276 [(1552,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])],
  .comb 2277 [(1934,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 1 3 1)])],
  .comb 2278 [(2233,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub8 = true := by decide +kernel

def _p_Chart1_Step4_sub9 : List BankStep := [
  .comb 2279 [(1280,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 3)])],
  .comb 2280 [(2040,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 1)])],
  .comb 2281 [(1907,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2282 [(1942,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub9 = true := by decide +kernel

def _p_Chart1_Step4_sub10 : List BankStep := [
  .comb 2283 [(2198,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 2 1)])],
  .comb 2284 [(2201,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])],
  .comb 2285 [(1016,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 1)])],
  .comb 2286 [(1017,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub10 = true := by decide +kernel

def _p_Chart1_Step4_sub11 : List BankStep := [
  .comb 2287 [(1948,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m1 1 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 2 1)])],
  .comb 2288 [(1911,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2289 [(1912,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 3 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 2)])],
  .comb 2290 [(1913,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 2 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub11 = true := by decide +kernel

def _p_Chart1_Step4_sub12 : List BankStep := [
  .comb 2291 [(1950,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 2 1 2 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 3 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 2)])],
  .comb 2292 [(1418,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 1 3 2)])],
  .comb 2293 [(1952,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m1 2 1)])],
  .comb 2294 [(1430,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub12 = true := by decide +kernel

def _p_Chart1_Step4_sub13 : List BankStep := [
  .comb 2295 [(1710,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 1 1)])],
  .comb 2296 [(2066,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 3 1)])],
  .comb 2297 [(2105,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 2 1)])],
  .comb 2298 [(1824,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub13 = true := by decide +kernel

def _p_Chart1_Step4_sub14 : List BankStep := [
  .comb 2299 [(1055,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])],
  .comb 2300 [(1793,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 2 3 3)])],
  .comb 2301 [(1924,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(662,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 2 1 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 1 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 1)])],
  .comb 2302 [(666,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub14 = true := by decide +kernel

def _p_Chart1_Step4_sub15 : List BankStep := [
  .comb 2303 [(698,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m1 3 2)])],
  .comb 2304 [(735,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 3)])],
  .comb 2305 [(738,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2306 [(771,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub15 = true := by decide +kernel

def _p_Chart1_Step4_sub16 : List BankStep := [
  .comb 2307 [(774,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 1)])],
  .comb 2308 [(789,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 3 3)])],
  .comb 2309 [(792,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])],
  .comb 2310 [(1564,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub16 = true := by decide +kernel

def _p_Chart1_Step4_sub17 : List BankStep := [
  .comb 2311 [(855,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2312 [(1915,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 2 1)])],
  .comb 2313 [(2293,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 1)])],
  .comb 2314 [(1637,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub17 = true := by decide +kernel

def _p_Chart1_Step4_sub18 : List BankStep := [
  .comb 2315 [(1576,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2316 [(1887,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 2)])],
  .comb 2317 [(1852,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 2)])],
  .comb 2318 [(1821,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub18 = true := by decide +kernel

def _p_Chart1_Step4_sub19 : List BankStep := [
  .comb 2319 [(1953,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 2)])],
  .comb 2320 [(2162,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2321 [(1923,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 3 1)])],
  .comb 2322 [(2298,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub19 = true := by decide +kernel

def _p_Chart1_Step4_sub20 : List BankStep := [
  .comb 2323 [(2256,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2324 [(1894,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 2 3 1)])],
  .comb 2325 [(1863,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2326 [(1801,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub20 = true := by decide +kernel

def _p_Chart1_Step4_sub21 : List BankStep := [
  .comb 2327 [(1830,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2328 [(1927,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2329 [(1803,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2330 [(1831,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub21 = true := by decide +kernel

def _p_Chart1_Step4_sub22 : List BankStep := [
  .comb 2331 [(1928,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2332 [(1866,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2333 [(1832,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2334 [(1929,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub22 = true := by decide +kernel

def _p_Chart1_Step4_sub23 : List BankStep := [
  .comb 2335 [(1834,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 1)])],
  .comb 2336 [(1933,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 3 1)])],
  .comb 2337 [(1870,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 2 3 1)])],
  .comb 2338 [(2031,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub23 = true := by decide +kernel

def _p_Chart1_Step4_sub24 : List BankStep := [
  .comb 2339 [(1872,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 1)])],
  .comb 2340 [(1808,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 1)])],
  .comb 2341 [(2088,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 1)])],
  .comb 2342 [(1938,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub24 = true := by decide +kernel

def _p_Chart1_Step4_sub25 : List BankStep := [
  .comb 2343 [(1940,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 2 2 2)])],
  .comb 2344 [(1941,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 2 2 2)])],
  .comb 2345 [(1880,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 2 3 2)])],
  .comb 2346 [(1845,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub25 = true := by decide +kernel

def _p_Chart1_Step4_sub26 : List BankStep := [
  .comb 2347 [(1817,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 2 3 2)])],
  .comb 2348 [(2285,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 1)])],
  .comb 2349 [(2286,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 1 3 1)])],
  .comb 2350 [(1818,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub26 = true := by decide +kernel

def _p_Chart1_Step4_sub27 : List BankStep := [
  .comb 2351 [(1856,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 3 1)])],
  .comb 2352 [(2299,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 0 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 1 3 2)])],
  .comb 2353 [(1957,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])],
  .comb 2354 [(1072,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub27 = true := by decide +kernel

def _p_Chart1_Step4_sub28 : List BankStep := [
  .comb 2355 [(1082,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 3 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 3 3)])],
  .comb 2356 [(1086,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 3 3)])],
  .comb 2357 [(1090,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 3 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2358 [(1094,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub28 = true := by decide +kernel

def _p_Chart1_Step4_sub29 : List BankStep := [
  .comb 2359 [(1110,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 3 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 2 3 1)])],
  .comb 2360 [(1665,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 3 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2361 [(1859,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 3 2)])],
  .comb 2362 [(2220,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub29 = true := by decide +kernel

def _p_Chart1_Step4_sub30 : List BankStep := [
  .comb 2363 [(2009,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2364 [(1140,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 3 3)])],
  .comb 2365 [(1144,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 2 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 2 3 1)])],
  .comb 2366 [(2114,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub30 = true := by decide +kernel

def _p_Chart1_Step4_sub31 : List BankStep := [
  .comb 2367 [(1222,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 1 2 2 1 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m2 1 2 3 3)])],
  .comb 2368 [(1961,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])],
  .comb 2369 [(2180,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 2)])],
  .comb 2370 [(2022,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub31 = true := by decide +kernel

def _p_Chart1_Step4_sub32 : List BankStep := [
  .comb 2371 [(2078,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 2 2)])],
  .comb 2372 [(2263,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])],
  .comb 2373 [(2264,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 1)])],
  .comb 2374 [(1611,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub32 = true := by decide +kernel

def _p_Chart1_Step4_sub33 : List BankStep := [
  .comb 2375 [(1612,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2376 [(1545,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2377 [(1546,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2378 [(1548,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub33 = true := by decide +kernel

def _p_Chart1_Step4_sub34 : List BankStep := [
  .comb 2379 [(1867,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 3 3 2)])],
  .comb 2380 [(1930,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 2 2 1)])],
  .comb 2381 [(1868,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 3 2)])],
  .comb 2382 [(1833,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub34 = true := by decide +kernel

def _p_Chart1_Step4_sub35 : List BankStep := [
  .comb 2383 [(1805,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 3 3 2)])],
  .comb 2384 [(1932,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 1 2 1)])],
  .comb 2385 [(1873,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 3 1)])],
  .comb 2386 [(1937,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub35 = true := by decide +kernel

def _p_Chart1_Step4_sub36 : List BankStep := [
  .comb 2387 [(1905,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 1 3 4)])],
  .comb 2388 [(2279,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 1 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 1 2 1 3 4)])],
  .comb 2389 [(1623,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2390 [(1559,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub36 = true := by decide +kernel

def _p_Chart1_Step4_sub37 : List BankStep := [
  .comb 2391 [(1296,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2392 [(1297,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2393 [(1746,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2394 [(1685,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub37 = true := by decide +kernel

def _p_Chart1_Step4_sub38 : List BankStep := [
  .comb 2395 [(1624,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 2)])],
  .comb 2396 [(2280,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2397 [(2041,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2398 [(1325,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub38 = true := by decide +kernel

def _p_Chart1_Step4_sub39 : List BankStep := [
  .comb 2399 [(1326,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2400 [(2283,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2401 [(2199,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2402 [(1336,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub39 = true := by decide +kernel

def _p_Chart1_Step4_sub40 : List BankStep := [
  .comb 2403 [(1337,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 4)])],
  .comb 2404 [(1338,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 2)])],
  .comb 2405 [(1339,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2406 [(1340,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub40 = true := by decide +kernel

def _p_Chart1_Step4_sub41 : List BankStep := [
  .comb 2407 [(1341,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2408 [(1350,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 3 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 1 2 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 1 2 2 1 3 4)])],
  .comb 2409 [(1690,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 4)])],
  .comb 2410 [(1691,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub41 = true := by decide +kernel

def _p_Chart1_Step4_sub42 : List BankStep := [
  .comb 2411 [(1561,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 3)])],
  .comb 2412 [(2284,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 3)])],
  .comb 2413 [(1356,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 4 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 3 2 2 3 2)])],
  .comb 2414 [(1754,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub42 = true := by decide +kernel

def _p_Chart1_Step4_sub43 : List BankStep := [
  .comb 2415 [(1755,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2416 [(1756,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2417 [(1563,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 4 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 1)])],
  .comb 2418 [(1370,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 0 2 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 0 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub43 = true := by decide +kernel

def _p_Chart1_Step4_sub44 : List BankStep := [
  .comb 2419 [(1565,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 3)])],
  .comb 2420 [(2098,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 3)])],
  .comb 2421 [(1374,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 2 3 2)])],
  .comb 2422 [(1567,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub44 = true := by decide +kernel

def _p_Chart1_Step4_sub45 : List BankStep := [
  .comb 2423 [(1396,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 2)])],
  .comb 2424 [(1397,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2425 [(1633,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 2)])],
  .comb 2426 [(1765,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub45 = true := by decide +kernel

def _p_Chart1_Step4_sub46 : List BankStep := [
  .comb 2427 [(1635,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 2)])],
  .comb 2428 [(1885,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2429 [(1820,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 1)])],
  .comb 2430 [(1849,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 3 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub46 = true := by decide +kernel

def _p_Chart1_Step4_sub47 : List BankStep := [
  .comb 2431 [(1951,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 1)])],
  .comb 2432 [(1446,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 1 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 2 3 3)])],
  .comb 2433 [(1451,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 3 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 2 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2434 [(1456,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub47 = true := by decide +kernel

def _p_Chart1_Step4_sub48 : List BankStep := [
  .comb 2435 [(1461,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 4)])],
  .comb 2436 [(1768,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 4)])],
  .comb 2437 [(1701,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 3),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 3),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 4)])],
  .comb 2438 [(1464,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub48 = true := by decide +kernel

def _p_Chart1_Step4_sub49 : List BankStep := [
  .comb 2439 [(1702,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 4 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2440 [(1468,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 4 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 3 2 2 3 2)])],
  .comb 2441 [(1770,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 4 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 2)])],
  .comb 2442 [(1479,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 3 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub49 = true := by decide +kernel

def _p_Chart1_Step4_sub50 : List BankStep := [
  .comb 2443 [(1481,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 3 2 2 3 2)])],
  .comb 2444 [(1483,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 2 2 2 3 2)])],
  .comb 2445 [(1707,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2446 [(1954,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub50 = true := by decide +kernel

def _p_Chart1_Step4_sub51 : List BankStep := [
  .comb 2447 [(1890,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2448 [(2254,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2449 [(2161,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 2)])],
  .comb 2450 [(2164,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub51 = true := by decide +kernel

def _p_Chart1_Step4_sub52 : List BankStep := [
  .comb 2451 [(2255,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2452 [(1653,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 0 2 1 2 3 2)])],
  .comb 2453 [(1654,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2454 [(1655,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 1 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub52 = true := by decide +kernel

def _p_Chart1_Step4_sub53 : List BankStep := [
  .comb 2455 [(1589,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 3 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 3 2 1 3 1)])],
  .comb 2456 [(1590,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 1)])],
  .comb 2457 [(1591,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 2 2 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 3 2 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2458 [(1517,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub53 = true := by decide +kernel

def _p_Chart1_Step4_sub54 : List BankStep := [
  .comb 2459 [(1518,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 3 3 2)])],
  .comb 2460 [(1521,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 3 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 4 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 3 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 3 2 1 3 4)])],
  .comb 2461 [(1788,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 3 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 4 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 4)])],
  .comb 2462 [(1789,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 4 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 3 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub54 = true := by decide +kernel

def _p_Chart1_Step4_sub55 : List BankStep := [
  .comb 2463 [(1526,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 4 1 3 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 4 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 3 2 2 3 2)])],
  .comb 2464 [(1596,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 4 1 3 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 4 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 3 2 2 3 1)])],
  .comb 2465 [(1719,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 4 1 1 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 3),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 4)])],
  .comb 2466 [(1720,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 4 1 1 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 3 1 1 2 4 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub55 = true := by decide +kernel

def _p_Chart1_Step4_sub56 : List BankStep := [
  .comb 2467 [(1659,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 4 1 2 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 3 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 3 1 3 2 1 3 2)])],
  .comb 2468 [(1790,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 4 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 3),_p_Chart1_Step4_tP 4 (_p_Chart1_Step4_m3 0 1 1 1 3 4)])],
  .comb 2469 [(1792,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 4 2 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 3 2 2)])],
  .comb 2470 [(1893,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 2 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub56 = true := by decide +kernel

def _p_Chart1_Step4_sub57 : List BankStep := [
  .comb 2471 [(2259,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0]),(664,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 4 1 2)])],
  .comb 2472 [(676,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 _p_Chart1_Step4_m0])],
  .comb 2473 [(700,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 1)])],
  .comb 2474 [(714,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 2 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub57 = true := by decide +kernel

def _p_Chart1_Step4_sub58 : List BankStep := [
  .comb 2475 [(719,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m2 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])],
  .comb 2476 [(728,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 3 2)])],
  .comb 2477 [(730,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m2 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 2)])],
  .comb 2478 [(741,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub58 = true := by decide +kernel

def _p_Chart1_Step4_sub59 : List BankStep := [
  .comb 2479 [(744,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2480 [(777,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 1)])],
  .comb 2481 [(804,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])],
  .comb 2482 [(807,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub59 = true := by decide +kernel

def _p_Chart1_Step4_sub60 : List BankStep := [
  .comb 2483 [(1569,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 3)])],
  .comb 2484 [(2143,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 2 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 2)])],
  .comb 2485 [(2052,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 1)])],
  .comb 2486 [(853,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub60 = true := by decide +kernel

def _p_Chart1_Step4_sub61 : List BankStep := [
  .comb 2487 [(2311,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2488 [(2156,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 1 1 1)])],
  .comb 2489 [(2157,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 2 1 1)])],
  .comb 2490 [(1704,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub61 = true := by decide +kernel

def _p_Chart1_Step4_sub62 : List BankStep := [
  .comb 2491 [(1577,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2492 [(1916,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 2 3 1)])],
  .comb 2493 [(1918,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])],
  .comb 2494 [(1853,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub62 = true := by decide +kernel

def _p_Chart1_Step4_sub63 : List BankStep := [
  .comb 2495 [(2321,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 2 2 3 2)])],
  .comb 2496 [(2001,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2497 [(2166,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])],
  .comb 2498 [(2167,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub63 = true := by decide +kernel

def _p_Chart1_Step4_sub64 : List BankStep := [
  .comb 2499 [(2067,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 2)])],
  .comb 2500 [(2212,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 2)])],
  .comb 2501 [(2068,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])],
  .comb 2502 [(2069,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub64 = true := by decide +kernel

def _p_Chart1_Step4_sub65 : List BankStep := [
  .comb 2503 [(2324,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m2 1 2 2 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m2 1 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 1 3 2)])],
  .comb 2504 [(2070,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m2 2 2 3 1)])],
  .comb 2505 [(2172,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 3 2 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 1)])],
  .comb 2506 [(2174,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub65 = true := by decide +kernel

def _p_Chart1_Step4_sub66 : List BankStep := [
  .comb 2507 [(2072,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2508 [(2073,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])],
  .comb 2509 [(2074,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])],
  .comb 2510 [(2075,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub66 = true := by decide +kernel

def _p_Chart1_Step4_sub67 : List BankStep := [
  .comb 2511 [(940,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2512 [(942,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 2 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 0 2 2 2 3 1)])],
  .comb 2513 [(1898,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2514 [(1962,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub67 = true := by decide +kernel

def _p_Chart1_Step4_sub68 : List BankStep := [
  .comb 2515 [(2327,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2516 [(2120,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2517 [(1899,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2518 [(1964,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub68 = true := by decide +kernel

def _p_Chart1_Step4_sub69 : List BankStep := [
  .comb 2519 [(2330,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 1 3 1)])],
  .comb 2520 [(2121,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2521 [(2333,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2522 [(2122,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub69 = true := by decide +kernel

def _p_Chart1_Step4_sub70 : List BankStep := [
  .comb 2523 [(1900,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])],
  .comb 2524 [(1902,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2525 [(2335,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 3 1)])],
  .comb 2526 [(2124,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub70 = true := by decide +kernel

def _p_Chart1_Step4_sub71 : List BankStep := [
  .comb 2527 [(2337,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 1 2 3 1)])],
  .comb 2528 [(2126,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])],
  .comb 2529 [(1972,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 1)])],
  .comb 2530 [(2131,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub71 = true := by decide +kernel

def _p_Chart1_Step4_sub72 : List BankStep := [
  .comb 2531 [(1875,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 2)])],
  .comb 2532 [(2042,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2533 [(2044,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2534 [(2136,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub72 = true := by decide +kernel

def _p_Chart1_Step4_sub73 : List BankStep := [
  .comb 2535 [(2137,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 1 2)])],
  .comb 2536 [(1881,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 1 3 1)])],
  .comb 2537 [(1844,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 2 3 1)])],
  .comb 2538 [(1981,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub73 = true := by decide +kernel

def _p_Chart1_Step4_sub74 : List BankStep := [
  .comb 2539 [(2047,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])],
  .comb 2540 [(2142,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 2 2 1)])],
  .comb 2541 [(2144,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 1)])],
  .comb 2542 [(2050,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub74 = true := by decide +kernel

def _p_Chart1_Step4_sub75 : List BankStep := [
  .comb 2543 [(2148,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 1)])],
  .comb 2544 [(2054,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])],
  .comb 2545 [(2055,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 2 2)])],
  .comb 2546 [(1886,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 2 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub75 = true := by decide +kernel

def _p_Chart1_Step4_sub76 : List BankStep := [
  .comb 2547 [(1851,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 1)])],
  .comb 2548 [(2061,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])],
  .comb 2549 [(2062,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2550 [(2063,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub76 = true := by decide +kernel

def _p_Chart1_Step4_sub77 : List BankStep := [
  .comb 2551 [(1997,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])],
  .comb 2552 [(1998,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])],
  .comb 2553 [(2160,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2554 [(2163,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub77 = true := by decide +kernel

def _p_Chart1_Step4_sub78 : List BankStep := [
  .comb 2555 [(1858,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 1)])],
  .comb 2556 [(2006,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 1)])],
  .comb 2557 [(1074,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 3 2)])],
  .comb 2558 [(1078,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub78 = true := by decide +kernel

def _p_Chart1_Step4_sub79 : List BankStep := [
  .comb 2559 [(2357,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 3 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 3),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2560 [(1102,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 2 3 3)])],
  .comb 2561 [(1664,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 1 3 3)])],
  .comb 2562 [(2359,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 2 2 3),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub79 = true := by decide +kernel

def _p_Chart1_Step4_sub80 : List BankStep := [
  .comb 2563 [(1796,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2564 [(2360,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 3 2 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2565 [(2260,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 1 3 2)])],
  .comb 2566 [(2363,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub80 = true := by decide +kernel

def _p_Chart1_Step4_sub81 : List BankStep := [
  .comb 2567 [(1167,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 2 3 1)])],
  .comb 2568 [(1170,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2569 [(2076,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])],
  .comb 2570 [(1605,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 3 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub81 = true := by decide +kernel

def _p_Chart1_Step4_sub82 : List BankStep := [
  .comb 2571 [(2116,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 2 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 1 2 3)])],
  .comb 2572 [(2019,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 3 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2573 [(2368,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 3 2)])],
  .comb 2574 [(2224,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub82 = true := by decide +kernel

def _p_Chart1_Step4_sub83 : List BankStep := [
  .comb 2575 [(2370,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])],
  .comb 2576 [(2372,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 2 3 1)])],
  .comb 2577 [(2079,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 1)])],
  .comb 2578 [(2024,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub83 = true := by decide +kernel

def _p_Chart1_Step4_sub84 : List BankStep := [
  .comb 2579 [(2025,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 1 2 2 1)])],
  .comb 2580 [(2376,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2581 [(2378,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2582 [(1672,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub84 = true := by decide +kernel

def _p_Chart1_Step4_sub85 : List BankStep := [
  .comb 2583 [(1673,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2584 [(1549,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2585 [(1965,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 1 3 2)])],
  .comb 2586 [(1901,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub85 = true := by decide +kernel

def _p_Chart1_Step4_sub86 : List BankStep := [
  .comb 2587 [(1966,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 2 1 3 2)])],
  .comb 2588 [(2382,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 1 3 2 1)])],
  .comb 2589 [(1903,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m1 3 3)])],
  .comb 2590 [(1904,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub86 = true := by decide +kernel

def _p_Chart1_Step4_sub87 : List BankStep := [
  .comb 2591 [(1968,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 3 3 2)])],
  .comb 2592 [(2127,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m2 0 3 1 1)])],
  .comb 2593 [(1970,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 3 2 1 3 1)])],
  .comb 2594 [(2130,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub87 = true := by decide +kernel

def _p_Chart1_Step4_sub88 : List BankStep := [
  .comb 2595 [(1839,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 4 3 1)])],
  .comb 2596 [(2039,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2597 [(1874,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 2 2 1 3 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 1 1 2 3 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m3 1 1 2 2 3 3)])],
  .comb 2598 [(1684,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub88 = true := by decide +kernel

def _p_Chart1_Step4_sub89 : List BankStep := [
  .comb 2599 [(2390,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2600 [(1295,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1)])],
  .comb 2601 [(2392,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2602 [(1299,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub89 = true := by decide +kernel

def _p_Chart1_Step4_sub90 : List BankStep := [
  .comb 2603 [(1302,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 4 3 1)])],
  .comb 2604 [(1747,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2605 [(2394,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 4 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 3 3 2)])],
  .comb 2606 [(1687,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub90 = true := by decide +kernel

def _p_Chart1_Step4_sub91 : List BankStep := [
  .comb 2607 [(2395,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2608 [(2396,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 2 2 3 2)])],
  .comb 2609 [(2281,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 1 2 2 3 2)])],
  .comb 2610 [(2241,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub91 = true := by decide +kernel

def _p_Chart1_Step4_sub92 : List BankStep := [
  .comb 2611 [(1327,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2612 [(2244,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 2 1 1 2 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m3 0 1 1 2 2 2)])],
  .comb 2613 [(1335,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 2)])],
  .comb 2614 [(2406,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub92 = true := by decide +kernel

def _p_Chart1_Step4_sub93 : List BankStep := [
  .comb 2615 [(1343,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2616 [(1344,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 4 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 2 3 1)])],
  .comb 2617 [(1345,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 2)])],
  .comb 2618 [(1352,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 2 2 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub93 = true := by decide +kernel

def _p_Chart1_Step4_sub94 : List BankStep := [
  .comb 2619 [(2410,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2620 [(1626,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2621 [(1757,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2622 [(1758,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub94 = true := by decide +kernel

def _p_Chart1_Step4_sub95 : List BankStep := [
  .comb 2623 [(1759,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2624 [(1562,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1)])],
  .comb 2625 [(2245,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1)])],
  .comb 2626 [(1693,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub95 = true := by decide +kernel

def _p_Chart1_Step4_sub96 : List BankStep := [
  .comb 2627 [(2288,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2628 [(1382,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 1 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2629 [(1384,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 4 1 1 2 1 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 2 2 1 3 1)])],
  .comb 2630 [(1571,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 4 1 1 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub96 = true := by decide +kernel

def _p_Chart1_Step4_sub97 : List BankStep := [
  .comb 2631 [(1395,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 3),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 3)])],
  .comb 2632 [(2423,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 3 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 4 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 2)])],
  .comb 2633 [(1399,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2634 [(1632,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 3),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub97 = true := by decide +kernel

def _p_Chart1_Step4_sub98 : List BankStep := [
  .comb 2635 [(1574,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2636 [(2425,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m4 0 1 1 3 2 2 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2637 [(2249,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 2 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart1_Step4_tP 2 (_p_Chart1_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2638 [(1766,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart1_Step4_tP 1 (_p_Chart1_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub98 = true := by decide +kernel

def _p_Chart1_Step4_sub99 : List BankStep := [
  .comb 2639 [(1698,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 3 2 2 3 2)])],
  .comb 2640 [(2290,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 3 3 1),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m3 0 2 2 2 3 2)])],
  .comb 2641 [(1994,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 2 2 2 3 2)])],
  .comb 2642 [(2430,[_p_Chart1_Step4_tP 1 _p_Chart1_Step4_m0]),(674,[_p_Chart1_Step4_tN 1 (_p_Chart1_Step4_m3 0 1 1 3 2 2),_p_Chart1_Step4_tN 0 (_p_Chart1_Step4_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) _p_Chart1_Step4_sub99 = true := by decide +kernel

def stepChunk4 : List BankStep := _p_Chart1_Step4_sub0 ++ _p_Chart1_Step4_sub1 ++ _p_Chart1_Step4_sub2 ++ _p_Chart1_Step4_sub3 ++ _p_Chart1_Step4_sub4 ++ _p_Chart1_Step4_sub5 ++ _p_Chart1_Step4_sub6 ++ _p_Chart1_Step4_sub7 ++ _p_Chart1_Step4_sub8 ++ _p_Chart1_Step4_sub9 ++ _p_Chart1_Step4_sub10 ++ _p_Chart1_Step4_sub11 ++ _p_Chart1_Step4_sub12 ++ _p_Chart1_Step4_sub13 ++ _p_Chart1_Step4_sub14 ++ _p_Chart1_Step4_sub15 ++ _p_Chart1_Step4_sub16 ++ _p_Chart1_Step4_sub17 ++ _p_Chart1_Step4_sub18 ++ _p_Chart1_Step4_sub19 ++ _p_Chart1_Step4_sub20 ++ _p_Chart1_Step4_sub21 ++ _p_Chart1_Step4_sub22 ++ _p_Chart1_Step4_sub23 ++ _p_Chart1_Step4_sub24 ++ _p_Chart1_Step4_sub25 ++ _p_Chart1_Step4_sub26 ++ _p_Chart1_Step4_sub27 ++ _p_Chart1_Step4_sub28 ++ _p_Chart1_Step4_sub29 ++ _p_Chart1_Step4_sub30 ++ _p_Chart1_Step4_sub31 ++ _p_Chart1_Step4_sub32 ++ _p_Chart1_Step4_sub33 ++ _p_Chart1_Step4_sub34 ++ _p_Chart1_Step4_sub35 ++ _p_Chart1_Step4_sub36 ++ _p_Chart1_Step4_sub37 ++ _p_Chart1_Step4_sub38 ++ _p_Chart1_Step4_sub39 ++ _p_Chart1_Step4_sub40 ++ _p_Chart1_Step4_sub41 ++ _p_Chart1_Step4_sub42 ++ _p_Chart1_Step4_sub43 ++ _p_Chart1_Step4_sub44 ++ _p_Chart1_Step4_sub45 ++ _p_Chart1_Step4_sub46 ++ _p_Chart1_Step4_sub47 ++ _p_Chart1_Step4_sub48 ++ _p_Chart1_Step4_sub49 ++ _p_Chart1_Step4_sub50 ++ _p_Chart1_Step4_sub51 ++ _p_Chart1_Step4_sub52 ++ _p_Chart1_Step4_sub53 ++ _p_Chart1_Step4_sub54 ++ _p_Chart1_Step4_sub55 ++ _p_Chart1_Step4_sub56 ++ _p_Chart1_Step4_sub57 ++ _p_Chart1_Step4_sub58 ++ _p_Chart1_Step4_sub59 ++ _p_Chart1_Step4_sub60 ++ _p_Chart1_Step4_sub61 ++ _p_Chart1_Step4_sub62 ++ _p_Chart1_Step4_sub63 ++ _p_Chart1_Step4_sub64 ++ _p_Chart1_Step4_sub65 ++ _p_Chart1_Step4_sub66 ++ _p_Chart1_Step4_sub67 ++ _p_Chart1_Step4_sub68 ++ _p_Chart1_Step4_sub69 ++ _p_Chart1_Step4_sub70 ++ _p_Chart1_Step4_sub71 ++ _p_Chart1_Step4_sub72 ++ _p_Chart1_Step4_sub73 ++ _p_Chart1_Step4_sub74 ++ _p_Chart1_Step4_sub75 ++ _p_Chart1_Step4_sub76 ++ _p_Chart1_Step4_sub77 ++ _p_Chart1_Step4_sub78 ++ _p_Chart1_Step4_sub79 ++ _p_Chart1_Step4_sub80 ++ _p_Chart1_Step4_sub81 ++ _p_Chart1_Step4_sub82 ++ _p_Chart1_Step4_sub83 ++ _p_Chart1_Step4_sub84 ++ _p_Chart1_Step4_sub85 ++ _p_Chart1_Step4_sub86 ++ _p_Chart1_Step4_sub87 ++ _p_Chart1_Step4_sub88 ++ _p_Chart1_Step4_sub89 ++ _p_Chart1_Step4_sub90 ++ _p_Chart1_Step4_sub91 ++ _p_Chart1_Step4_sub92 ++ _p_Chart1_Step4_sub93 ++ _p_Chart1_Step4_sub94 ++ _p_Chart1_Step4_sub95 ++ _p_Chart1_Step4_sub96 ++ _p_Chart1_Step4_sub97 ++ _p_Chart1_Step4_sub98 ++ _p_Chart1_Step4_sub99

theorem step4_ok : checkStepChunk bank (deg3Guards 1) stepChunk4 = true := by
  unfold stepChunk4 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
