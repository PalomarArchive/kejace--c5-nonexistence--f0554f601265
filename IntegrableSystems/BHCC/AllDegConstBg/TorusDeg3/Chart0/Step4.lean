import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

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
  .comb 2204 [(1776,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2205 [(1872,[tN 0 m0]),(625,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2206 [(1778,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2207 [(1875,[tN 0 m0]),(625,[tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 2208 [(1811,[tN 0 m0]),(625,[tN 0 (m2 1 2 3 1)])],
  .comb 2209 [(1949,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2210 [(1813,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2211 [(1814,[tN 0 m0]),(625,[tP 1 (m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 2212 [(1752,[tN 0 m0]),(625,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2213 [(1880,[tN 0 m0]),(625,[tN 0 (m2 0 2 2 1)])],
  .comb 2214 [(1846,[tN 0 m0]),(625,[tN 0 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2215 [(1883,[tN 0 m0]),(625,[tP 1 (m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 2216 [(1884,[tN 0 m0]),(625,[tP 1 (m2 0 2 2 2)])],
  .comb 2217 [(1789,[tN 0 m0]),(625,[tP 1 (m3 1 2 2 2 3 1)])],
  .comb 2218 [(2143,[tN 0 m0]),(625,[tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2219 [(1759,[tN 0 m0]),(625,[tN 0 (m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 2220 [(1860,[tN 0 m0]),(625,[tN 0 (m2 1 2 3 2),tN 0 (m3 1 1 2 1 3 2),tN 1 (m2 1 1 3 3)])],
  .comb 2221 [(1864,[tN 0 m0]),(625,[tN 0 (m3 1 2 2 1 3 1),tN 1 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2222 [(2158,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1),tN 1 (m3 0 1 2 1 3 2)])],
  .comb 2223 [(2159,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 2 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 2224 [(1899,[tN 0 m0]),(625,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2225 [(1009,[tN 0 m0]),(625,[tP 1 (m2 1 2 2 2),tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2226 [(1012,[tN 0 m0]),(625,[tP 1 (m2 0 2 2 2),tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2227 [(1020,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 3 3 2),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 2228 [(1024,[tN 0 m0]),(625,[tP 1 (m3 0 2 1 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3)])],
  .comb 2229 [(1028,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 3 2 2),tP 1 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2230 [(1032,[tN 0 m0]),(625,[tP 1 (m3 0 2 1 2 2 2),tP 1 (m3 0 2 1 1 2 3),tP 1 (m4 0 2 1 1 2 2 3 1)])],
  .comb 2231 [(1048,[tN 0 m0]),(625,[tP 1 (m2 1 3 3 2),tP 1 (m3 1 2 2 1 3 2),tP 1 (m2 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 2232 [(1052,[tN 0 m0]),(625,[tP 1 (m2 1 3 2 2),tP 1 (m2 1 2 2 3),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 2233 [(1866,[tN 0 m0]),(625,[tN 0 (m2 1 2 3 2),tN 0 (m3 1 1 2 1 3 2),tN 0 (m2 1 1 3 3)])],
  .comb 2234 [(1604,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 2 2 2),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2235 [(2082,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 2236 [(1939,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2237 [(1083,[tN 0 m0]),(625,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 2 2 1 3 2),tN 0 (m2 0 2 3 3)])],
  .comb 2238 [(1086,[tN 0 m0]),(625,[tP 2 (m3 0 2 1 1 2 2),tP 2 (m2 0 2 2 3),tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2239 [(1605,[tN 0 m0]),(625,[tN 0 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2),tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 2240 [(2007,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2241 [(1975,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2242 [(1152,[tN 0 m0]),(625,[tN 0 (m2 1 3 3 2),tN 1 (m3 1 2 2 1 3 2),tN 1 (m2 1 2 3 3)])],
  .comb 2243 [(1902,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 2244 [(2049,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2245 [(1941,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2246 [(1977,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 2247 [(2123,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 2248 [(2124,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2249 [(2125,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2250 [(1549,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2251 [(1550,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 2252 [(1551,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2253 [(1483,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2254 [(1484,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2255 [(1486,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 2256 [(1808,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 3 3 2)])],
  .comb 2257 [(1873,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 2 2 1)])],
  .comb 2258 [(1809,[tN 0 m0]),(625,[tN 0 (m2 1 3 3 2)])],
  .comb 2259 [(1777,[tN 0 m0]),(625,[tP 1 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 2260 [(1749,[tN 0 m0]),(625,[tN 0 (m2 0 3 3 2)])],
  .comb 2261 [(1874,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 1 2 1)])],
  .comb 2262 [(1815,[tN 0 m0]),(625,[tN 0 (m2 1 3 3 1)])],
  .comb 2263 [(1879,[tN 0 m0]),(625,[tP 1 (m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 2264 [(1845,[tN 0 m0]),(625,[tP 1 (m3 1 2 2 1 3 3),tP 2 (m3 1 1 2 2 3 3),tP 2 (m3 1 1 2 1 3 4)])],
  .comb 2265 [(2137,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 1 (m3 0 1 2 2 3 3),tN 1 (m3 0 1 2 1 3 4)])],
  .comb 2266 [(1562,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2267 [(1497,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 2268 [(1232,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2269 [(1233,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2270 [(1689,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2271 [(1623,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 2272 [(1563,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 2273 [(2138,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2274 [(1959,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2275 [(1261,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 2276 [(1262,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2277 [(2141,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2278 [(2065,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2279 [(1272,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 3 2 1 3 3),tN 1 (m4 0 1 1 2 2 2 3 3),tN 1 (m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 2280 [(1273,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 2 (m4 0 2 1 1 2 2 3 3),tP 2 (m4 0 2 1 1 2 1 3 4)])],
  .comb 2281 [(1274,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2282 [(1275,[tN 0 m0]),(625,[tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2283 [(1276,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 3 2 3 3 1),tP 2 (m4 0 1 1 2 2 4 3 1),tP 2 (m4 0 1 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 2284 [(1277,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 1 2 4 3 1),tP 2 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2285 [(1286,[tN 0 m0]),(625,[tN 0 (m3 1 3 2 1 3 3),tN 1 (m3 1 2 2 2 3 3),tN 1 (m3 1 2 2 1 3 4)])],
  .comb 2286 [(1628,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 2 (m4 0 1 1 1 2 2 3 3),tP 2 (m4 0 1 1 1 2 1 3 4)])],
  .comb 2287 [(1629,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 1 (m4 0 1 1 1 2 4 3 1),tN 1 (m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 2288 [(1499,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 2289 [(2142,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2),tP 2 (m4 0 1 1 1 2 1 3 3)])],
  .comb 2290 [(1292,[tN 0 m0]),(625,[tP 1 (m3 1 4 2 1 3 2),tP 1 (m3 1 3 2 2 3 2)])],
  .comb 2291 [(1697,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 2 2 1 3 3),tN 1 (m4 0 1 1 1 2 2 3 3),tN 1 (m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 2292 [(1698,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2293 [(1699,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 1 2 4 3 1),tP 2 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2294 [(1501,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 2295 [(1306,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 1 2 1 3 3),tP 2 (m3 0 2 2 2 3 3),tP 2 (m3 0 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 2296 [(1503,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 1 (m4 0 2 1 1 2 2 3 2),tN 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 2297 [(1995,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2),tP 2 (m4 0 1 1 1 2 1 3 3)])],
  .comb 2298 [(1310,[tN 0 m0]),(625,[tN 0 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 3 2 2 3 2)])],
  .comb 2299 [(1505,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 2300 [(1332,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2301 [(1333,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2302 [(1572,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 2303 [(1708,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 2304 [(1574,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 3 1 1 2 1 3 2)])],
  .comb 2305 [(1824,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2306 [(1762,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 2 3 1),tP 1 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2307 [(1792,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 3 2 2),tP 1 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 2308 [(1892,[tN 0 m0]),(625,[tN 0 (m3 0 3 1 1 2 2),tN 0 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2309 [(1382,[tN 0 m0]),(625,[tN 0 (m3 0 3 1 2 3 2),tN 0 (m3 0 2 1 3 3 2),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3)])],
  .comb 2310 [(1387,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 2 2 2),tP 1 (m3 0 2 1 3 2 2),tP 1 (m3 0 2 1 2 2 3),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2311 [(1392,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 2312 [(1397,[tN 0 m0]),(625,[tN 0 (m4 0 3 1 2 2 1 3 3),tN 0 (m4 0 2 1 3 2 1 3 3),tN 1 (m4 0 2 1 2 2 2 3 3),tN 1 (m4 0 2 1 2 2 1 3 4)])],
  .comb 2313 [(1711,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3),tN 1 (m4 0 1 1 2 2 2 3 3),tN 1 (m4 0 1 1 2 2 1 3 4)])],
  .comb 2314 [(1641,[tN 0 m0]),(625,[tN 0 (m4 0 3 1 1 2 1 3 3),tN 0 (m4 0 2 1 2 2 1 3 3),tN 1 (m4 0 2 1 1 2 2 3 3),tN 1 (m4 0 2 1 1 2 1 3 4)])],
  .comb 2315 [(1400,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 2 1 2 2 4 3 1),tP 2 (m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 2316 [(1642,[tN 0 m0]),(625,[tN 0 (m4 0 3 1 1 2 3 3 1),tN 0 (m4 0 2 1 2 2 3 3 1),tN 1 (m4 0 2 1 1 2 4 3 1),tN 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2317 [(1404,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2)])],
  .comb 2318 [(1713,[tN 0 m0]),(625,[tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2319 [(1415,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 2320 [(1417,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 3 2 2 3 2)])],
  .comb 2321 [(1419,[tN 0 m0]),(625,[tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2322 [(1647,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2323 [(1584,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 2 2 1),tN 0 (m3 0 3 1 2 3 1),tP 1 (m3 0 2 1 3 2 1),tN 0 (m3 0 2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 2324 [(1720,[tN 0 m0]),(625,[tN 0 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1),tN 1 (m3 0 1 1 3 2 2),tP 2 (m4 0 1 1 3 2 1 3 1),tN 0 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2325 [(1896,[tN 0 m0]),(625,[tP 2 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2326 [(1828,[tN 0 m0]),(625,[tP 2 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2327 [(2113,[tN 0 m0]),(625,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 2328 [(2038,[tN 0 m0]),(625,[tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2329 [(2040,[tN 0 m0]),(625,[tP 1 (m3 0 2 1 1 3 2)])],
  .comb 2330 [(2114,[tN 0 m0]),(625,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2331 [(1592,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 1 3 2),tP 1 (m4 0 2 1 2 2 1 3 1),tP 2 (m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 2332 [(1593,[tN 0 m0]),(625,[tN 0 (m3 0 2 1 3 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2333 [(1594,[tN 0 m0]),(625,[tN 0 (m3 0 3 1 3 3 1),tN 0 (m4 0 3 1 2 2 1 3 1)])],
  .comb 2334 [(1528,[tN 0 m0]),(625,[tN 0 (m3 0 2 1 3 2 2),tN 0 (m4 0 2 1 3 2 1 3 1)])],
  .comb 2335 [(1529,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 2 2 2),tP 1 (m4 0 3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 2336 [(1530,[tN 0 m0]),(625,[tP 1 (m3 0 3 1 2 2 1),tP 1 (m3 0 2 1 3 2 1),tP 1 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2337 [(1455,[tN 0 m0]),(625,[tP 2 (m4 0 2 1 3 2 1 3 3),tP 2 (m4 0 2 1 2 2 2 3 3),tP 2 (m4 0 2 1 2 2 1 3 4)])],
  .comb 2338 [(1456,[tN 0 m0]),(625,[tP 2 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 2 1 2 2 4 3 1),tP 2 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2339 [(1459,[tN 0 m0]),(625,[tP 1 (m4 0 3 1 3 2 1 3 3),tP 2 (m4 0 2 1 4 2 1 3 3),tP 2 (m4 0 2 1 3 2 2 3 3),tP 2 (m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 2340 [(1731,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 3 2 1 3 3),tP 2 (m4 0 1 1 4 2 1 3 3),tP 2 (m4 0 1 1 3 2 2 3 3),tP 2 (m4 0 1 1 3 2 1 3 4)])],
  .comb 2341 [(1732,[tN 0 m0]),(625,[tP 1 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 1 1 4 2 3 3 1),tP 2 (m4 0 1 1 3 2 4 3 1),tP 2 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2342 [(1464,[tN 0 m0]),(625,[tN 0 (m4 0 4 1 3 2 1 3 2),tN 0 (m4 0 3 1 4 2 1 3 2),tN 0 (m4 0 3 1 3 2 2 3 2)])],
  .comb 2343 [(1535,[tN 0 m0]),(625,[tN 0 (m4 0 4 1 3 2 1 3 1),tN 0 (m4 0 3 1 4 2 1 3 1),tN 0 (m4 0 3 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 2344 [(1660,[tN 0 m0]),(625,[tP 1 (m4 0 4 1 1 2 1 3 3),tP 2 (m4 0 3 1 2 2 1 3 3),tP 2 (m4 0 3 1 1 2 2 3 3),tP 2 (m4 0 3 1 1 2 1 3 4)])],
  .comb 2345 [(1661,[tN 0 m0]),(625,[tN 0 (m4 0 4 1 1 2 3 3 1),tN 1 (m4 0 3 1 2 2 3 3 1),tN 1 (m4 0 3 1 1 2 4 3 1),tN 1 (m4 0 3 1 1 2 3 3 2)])],
  .comb 2346 [(1599,[tN 0 m0]),(625,[tN 0 (m4 0 4 1 2 2 2 3 1),tN 0 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 3 2 1 3 2)])],
  .comb 2347 [(1733,[tN 0 m0]),(625,[tP 4 (m4 0 1 1 1 2 1 3 3),tP 4 (m3 0 1 1 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 2348 [(1735,[tN 0 m0]),(625,[tP 1 (m3 0 1 1 4 2 1),tP 1 (m3 0 1 1 3 2 2)])],
  .comb 2349 [(1831,[tN 0 m0]),(625,[tN 0 (m3 0 2 1 2 3 2),tN 1 (m3 0 1 1 3 3 2)])],
  .comb 2350 [(2120,[tN 0 m0]),(625,[tN 0 (m2 0 4 1 2)])],
  .comb 2351 [(637,[tP 1 m0]),(635,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 2352 [(663,[tP 1 m0]),(635,[tP 1 (m2 1 1 3 1)])],
  .comb 2353 [(679,[tP 1 m0]),(635,[tN 0 (m2 1 2 3 1),tP 2 (m3 1 1 2 1 3 1)])],
  .comb 2354 [(701,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])],
  .comb 2355 [(704,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 1 2 3),tP 1 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 2356 [(737,[tP 1 m0]),(635,[tP 1 (m2 1 1 2 3),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2357 [(782,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2358 [(785,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2359 [(2035,[tP 1 m0]),(635,[tP 1 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 2360 [(2036,[tP 1 m0]),(635,[tP 1 (m2 0 2 1 1)])],
  .comb 2361 [(1644,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2362 [(1514,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2363 [(2180,[tP 1 m0]),(635,[tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 2364 [(1857,[tP 1 m0]),(635,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2365 [(1797,[tP 1 m0]),(635,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2366 [(2186,[tP 1 m0]),(635,[tP 1 (m2 2 2 3 2)])],
  .comb 2367 [(1930,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 2368 [(1931,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2369 [(2042,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2370 [(2043,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2371 [(1973,[tP 1 m0]),(635,[tN 0 (m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 2372 [(2076,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2373 [(1974,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2374 [(2046,[tP 1 m0]),(635,[tN 0 (m2 0 3 2 1),tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2375 [(1832,[tP 1 m0]),(635,[tN 0 (m3 1 1 2 2 3 1),tP 1 (m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 2376 [(894,[tP 1 m0]),(635,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2377 [(2191,[tP 1 m0]),(635,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2378 [(1838,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2379 [(1903,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 2380 [(2196,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2381 [(2010,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2382 [(1839,[tP 1 m0]),(635,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2383 [(1905,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 2384 [(2200,[tP 1 m0]),(635,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2385 [(2011,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2386 [(2204,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2387 [(2012,[tP 1 m0]),(635,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 2388 [(1840,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2389 [(1842,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2390 [(2206,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2391 [(2013,[tP 1 m0]),(635,[tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 2392 [(2208,[tP 1 m0]),(635,[tP 1 (m2 1 2 3 1)])],
  .comb 2393 [(2015,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2394 [(1913,[tP 1 m0]),(635,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2395 [(2020,[tP 1 m0]),(635,[tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 2396 [(2214,[tP 1 m0]),(635,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2397 [(1817,[tP 1 m0]),(635,[tP 1 (m2 1 2 3 2),tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2398 [(1788,[tP 1 m0]),(635,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2399 [(1920,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 2400 [(2028,[tP 1 m0]),(635,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 2401 [(1964,[tP 1 m0]),(635,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2402 [(2221,[tP 1 m0]),(635,[tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2403 [(1935,[tP 1 m0]),(635,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 2404 [(1006,[tP 1 m0]),(635,[tP 1 (m3 1 2 2 1 3 1),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2405 [(2225,[tP 1 m0]),(635,[tN 1 (m2 1 2 2 2),tN 0 (m3 1 2 2 1 3 1),tN 0 (m2 1 1 2 3)])],
  .comb 2406 [(1016,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 2 3 3 2),tN 0 (m3 0 1 2 2 3 3)])],
  .comb 2407 [(2229,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 3 2 2),tN 0 (m3 0 1 1 2 2 3),tN 0 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 2408 [(1044,[tP 1 m0]),(635,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m2 2 3 3 2),tN 0 (m2 2 2 3 3)])],
  .comb 2409 [(2232,[tP 1 m0]),(635,[tN 0 (m2 1 3 2 2),tN 0 (m2 1 2 2 3),tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2410 [(1739,[tP 1 m0]),(635,[tP 1 (m3 0 2 1 1 2 3),tP 1 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2411 [(2234,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 2412 [(2121,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2413 [(2236,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2414 [(1121,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 2415 [(1149,[tP 1 m0]),(635,[tN 1 (m4 0 3 1 1 2 1 3 1),tN 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 2416 [(2243,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 2417 [(2084,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2418 [(2245,[tP 1 m0]),(635,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2419 [(2247,[tP 1 m0]),(635,[tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 2420 [(1978,[tP 1 m0]),(635,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 2421 [(1943,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2422 [(2253,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2423 [(2255,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 2424 [(1610,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2425 [(1611,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2426 [(1487,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2427 [(1906,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 2428 [(1841,[tP 1 m0]),(635,[tN 0 (m2 2 1 3 3)])],
  .comb 2429 [(1907,[tP 1 m0]),(635,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 2430 [(2259,[tP 1 m0]),(635,[tN 0 (m2 1 3 2 1)])],
  .comb 2431 [(1843,[tP 1 m0]),(635,[tN 0 (m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 2432 [(1844,[tP 1 m0]),(635,[tP 1 (m2 2 1 3 2)])],
  .comb 2433 [(1909,[tP 1 m0]),(635,[tN 0 (m2 0 3 3 2)])],
  .comb 2434 [(2016,[tP 1 m0]),(635,[tP 1 (m2 0 3 1 1)])],
  .comb 2435 [(1911,[tP 1 m0]),(635,[tP 1 (m3 0 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 2436 [(2019,[tP 1 m0]),(635,[tN 0 (m2 0 3 3 1)])],
  .comb 2437 [(1783,[tP 1 m0]),(635,[tN 0 (m3 1 2 2 3 3 1),tN 0 (m3 1 1 2 4 3 1)])],
  .comb 2438 [(1957,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 2 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2439 [(1816,[tP 1 m0]),(635,[tP 1 (m3 1 2 2 2 3 2),tP 1 (m3 1 2 2 1 3 3),tP 1 (m3 1 1 2 3 3 2),tP 2 (m3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 2440 [(1622,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 2441 [(2267,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2442 [(1231,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 1 2 4 3 1)])],
  .comb 2443 [(2269,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 4 3 1),tN 0 (m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 2444 [(1235,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2445 [(1238,[tP 1 m0]),(635,[tN 0 (m3 1 2 2 3 3 1),tN 0 (m3 1 1 2 4 3 1)])],
  .comb 2446 [(1690,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2447 [(2271,[tP 1 m0]),(635,[tP 1 (m3 0 1 2 4 3 1),tP 1 (m3 0 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 2448 [(1625,[tP 1 m0]),(635,[tN 0 (m3 0 2 2 3 3 1),tN 0 (m3 0 2 2 2 3 2)])],
  .comb 2449 [(2272,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2450 [(2273,[tP 1 m0]),(635,[tP 1 (m3 0 1 2 3 3 1),tP 1 (m3 0 1 2 2 3 2)])],
  .comb 2451 [(2139,[tP 1 m0]),(635,[tN 0 (m3 0 1 2 3 3 1),tN 0 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 2452 [(2099,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m3 0 1 1 1 2 3)])],
  .comb 2453 [(1263,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2454 [(2102,[tP 1 m0]),(635,[tP 1 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 2455 [(1271,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 2456 [(2283,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2)])],
  .comb 2457 [(1279,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 2 3 2),tP 2 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2458 [(1280,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 2459 [(1281,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 2 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 2460 [(1288,[tP 1 m0]),(635,[tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 1 2 4 3 2)])],
  .comb 2461 [(2287,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 1 2 4 3 1),tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2462 [(1565,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2463 [(1700,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 2464 [(1701,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 2 (m4 0 1 1 2 2 2 3 2),tP 2 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2465 [(1702,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 2 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2466 [(1500,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 1 2 4 3 1)])],
  .comb 2467 [(2103,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 2468 [(1633,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 3 3 1),tN 1 (m4 0 2 1 1 2 3 3 1),tN 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2469 [(2145,[tP 1 m0]),(635,[tN 0 (m3 0 2 2 3 3 1),tN 1 (m4 0 1 1 1 2 3 3 1),tN 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2470 [(1318,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 2 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2471 [(1320,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 1 3 1),tP 1 (m4 0 3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 2472 [(1508,[tP 1 m0]),(635,[tN 0 (m3 0 4 1 1 2 2),tN 0 (m3 0 3 1 2 2 2)])],
  .comb 2473 [(1331,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 1 2 4 3 2),tN 1 (m4 0 1 1 1 2 3 3 3)])],
  .comb 2474 [(2300,[tP 1 m0]),(635,[tN 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2)])],
  .comb 2475 [(1335,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 2476 [(1571,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 3 3 2),tP 2 (m4 0 1 1 1 2 2 3 3)])],
  .comb 2477 [(1511,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 4 3 1),tP 2 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2478 [(2302,[tP 1 m0]),(635,[tN 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2479 [(2107,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 3 3 1),tP 2 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 2480 [(1709,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2481 [(1638,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 3 3 1),tN 0 (m3 0 3 2 2 3 2)])],
  .comb 2482 [(2147,[tP 1 m0]),(635,[tN 0 (m3 0 2 2 3 3 1),tN 0 (m3 0 2 2 2 3 2)])],
  .comb 2483 [(1926,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 1 (m3 0 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 2484 [(2307,[tP 1 m0]),(635,[tN 1 (m3 0 1 1 3 2 2),tN 0 (m4 0 1 1 3 2 1 3 1)])],
  .comb 2485 [(2033,[tP 1 m0]),(635,[tP 1 (m3 0 3 1 1 2 2),tP 1 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2486 [(2034,[tP 1 m0]),(635,[tN 0 (m3 0 3 1 1 2 2),tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2487 [(1377,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 2 3 2),tN 0 (m4 0 2 1 1 2 2 3 2),tN 0 (m3 0 2 2 3 3 2),tN 0 (m3 0 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 2488 [(2310,[tP 1 m0]),(635,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m3 0 2 1 3 2 2),tN 0 (m3 0 2 1 2 2 3),tN 0 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2489 [(1390,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 4 3 1)])],
  .comb 2490 [(1391,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 1 2 4 3 1)])],
  .comb 2491 [(2311,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 4 3 1),tN 0 (m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 2492 [(1395,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 1 2 4 3 2)])],
  .comb 2493 [(1396,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2494 [(2315,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2495 [(1712,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 3 3 2),tP 1 (m4 0 1 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 2496 [(2316,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 4 3 1),tP 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2497 [(1578,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 2 2 2 3 2),tN 0 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2498 [(1579,[tP 1 m0]),(635,[tN 0 (m4 0 4 1 1 2 1 3 2),tN 0 (m4 0 3 1 2 2 1 3 2)])],
  .comb 2499 [(1516,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 2 2 3 3 1),tN 0 (m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 2500 [(1518,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 2501 [(1414,[tP 1 m0]),(635,[tN 0 (m4 0 3 1 1 2 3 3 2),tN 0 (m4 0 2 1 2 2 3 3 2),tN 0 (m4 0 2 1 2 2 2 3 3),tN 0 (m4 0 2 1 1 2 4 3 2),tN 1 (m4 0 2 1 1 2 3 3 3)])],
  .comb 2502 [(2320,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 2 (m4 0 2 1 3 2 3 3 1),tP 1 (m4 0 2 1 3 2 2 3 2),tP 1 (m4 0 2 1 2 2 4 3 1),tP 1 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2503 [(2321,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 2504 [(2323,[tP 1 m0]),(635,[tN 1 (m3 0 3 1 2 2 1),tP 2 (m3 0 3 1 2 3 1),tN 1 (m3 0 2 1 3 2 1),tP 2 (m3 0 2 1 3 3 1)])],
  .comb 2505 [(2324,[tP 1 m0]),(635,[tP 1 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1),tP 2 (m3 0 1 1 3 2 2),tN 1 (m4 0 1 1 3 2 1 3 1),tP 1 (m3 0 1 1 2 2 3),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2506 [(2325,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2507 [(2074,[tP 1 m0]),(635,[tP 1 (m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 2508 [(2075,[tP 1 m0]),(635,[tP 1 (m3 0 2 1 1 2 2)])],
  .comb 2509 [(2328,[tP 1 m0]),(635,[tP 1 (m3 0 1 1 2 3 2),tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2510 [(1929,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2511 [(2329,[tP 1 m0]),(635,[tN 0 (m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 2512 [(1656,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 1 3 3),tN 0 (m3 0 2 2 3 3 2),tN 1 (m3 0 2 2 2 3 3)])],
  .comb 2513 [(1657,[tP 1 m0]),(635,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 2 2 3 2)])],
  .comb 2514 [(1658,[tP 1 m0]),(635,[tP 1 (m3 0 3 2 1 3 2),tP 1 (m4 0 2 1 1 2 1 3 2)])],
  .comb 2515 [(2334,[tP 1 m0]),(635,[tP 1 (m3 0 3 1 2 2 2),tP 2 (m3 0 2 1 3 2 2),tP 1 (m4 0 2 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 2516 [(2335,[tP 1 m0]),(635,[tN 0 (m3 0 3 1 2 2 2),tN 0 (m4 0 3 1 2 2 1 3 1)])],
  .comb 2517 [(2336,[tP 1 m0]),(635,[tN 0 (m3 0 2 1 2 2 2),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2518 [(1454,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 3 3 1),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1)])],
  .comb 2519 [(2338,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 2 2 4 3 1),tN 0 (m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 2520 [(1457,[tP 1 m0]),(635,[tN 0 (m4 0 3 1 1 2 3 3 3),tN 1 (m4 0 2 1 2 2 3 3 3),tN 1 (m4 0 2 1 1 2 4 3 3),tN 1 (m4 0 2 1 1 2 3 3 4)])],
  .comb 2521 [(1730,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 1 2 3 3 3),tN 1 (m4 0 1 1 2 2 3 3 3),tN 1 (m4 0 1 1 1 2 4 3 3),tN 1 (m4 0 1 1 1 2 3 3 4)])],
  .comb 2522 [(2341,[tP 1 m0]),(635,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 1 (m4 0 1 1 4 2 3 3 1),tN 1 (m4 0 1 1 3 2 4 3 1),tN 1 (m4 0 1 1 3 2 3 3 2)])],
  .comb 2523 [(1463,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 3 3 2),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 2524 [(1533,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 3 3 1),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1)])],
  .comb 2525 [(1469,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 3 3 2),tP 1 (m4 0 4 1 1 2 2 3 3),tP 1 (m4 0 3 1 2 2 3 3 2),tP 1 (m4 0 3 1 2 2 2 3 3),tP 1 (m4 0 3 1 1 2 4 3 2),tP 2 (m4 0 3 1 1 2 3 3 3)])],
  .comb 2526 [(2345,[tP 1 m0]),(635,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 1 2 4 3 1),tP 1 (m4 0 3 1 1 2 3 3 2)])],
  .comb 2527 [(1598,[tP 1 m0]),(635,[tP 1 (m4 0 4 1 1 2 2 3 2),tP 1 (m4 0 4 1 1 2 1 3 3),tP 1 (m4 0 3 1 2 2 2 3 2),tP 1 (m4 0 3 1 2 2 1 3 3),tP 1 (m4 0 3 1 1 2 3 3 2),tP 2 (m4 0 3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 2528 [(2346,[tP 1 m0]),(635,[tP 2 (m4 0 4 1 2 2 2 3 1),tP 2 (m4 0 3 1 3 2 2 3 1),tP 1 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2529 [(1600,[tP 1 m0]),(635,[tN 0 (m3 0 4 1 1 2 1),tN 0 (m3 0 3 1 2 2 1)])],
  .comb 2530 [(1734,[tP 1 m0]),(635,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m3 0 1 2 4 3 1)])],
  .comb 2531 [(2080,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 2532 [(1937,[tP 1 m0]),(635,[tN 0 (m3 0 3 2 1 3 2),tN 1 (m2 0 3 3 3)])],
  .comb 2533 [(641,[tN 0 m0]),(639,[tP 1 m0])],
  .comb 2534 [(665,[tN 0 m0]),(639,[tN 0 (m2 1 1 3 1)])],
  .comb 2535 [(667,[tN 0 m0]),(639,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 2536 [(676,[tN 0 m0]),(639,[tP 1 (m2 0 2 3 1),tP 1 (m1 3 1)])],
  .comb 2537 [(680,[tN 0 m0]),(639,[tN 0 (m2 0 1 2 2),tP 2 (m3 0 1 2 1 3 1)])],
  .comb 2538 [(686,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 1 3 1),tN 0 (m2 1 2 3 1)])],
  .comb 2539 [(707,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 2540 [(710,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 1 2 3),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2541 [(1693,[tN 0 m0]),(639,[tP 1 (m2 1 1 2 3),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2542 [(758,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2543 [(761,[tN 0 m0]),(639,[tP 1 (m2 0 1 2 3),tP 1 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 2544 [(2144,[tN 0 m0]),(639,[tP 1 (m1 2 3),tP 1 (m2 2 2 3 1)])],
  .comb 2545 [(788,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2546 [(1963,[tN 0 m0]),(639,[tN 0 (m2 1 1 2 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2547 [(1509,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 2548 [(1894,[tN 0 m0]),(639,[tN 0 (m2 0 2 2 1)])],
  .comb 2549 [(2037,[tN 0 m0]),(639,[tN 0 (m2 0 2 1 1)])],
  .comb 2550 [(1714,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2551 [(1515,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 2552 [(1798,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2553 [(2152,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2554 [(1897,[tN 0 m0]),(639,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2555 [(2187,[tN 0 m0]),(639,[tN 0 (m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 2556 [(2369,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2557 [(2044,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2558 [(2371,[tN 0 m0]),(639,[tN 0 (m2 1 1 3 1)])],
  .comb 2559 [(2000,[tN 0 m0]),(639,[tN 0 (m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 2560 [(2045,[tN 0 m0]),(639,[tP 1 (m2 0 1 1 1)])],
  .comb 2561 [(1938,[tN 0 m0]),(639,[tN 0 (m2 0 2 3 1),tP 1 (m2 1 2 3 1)])],
  .comb 2562 [(2192,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2563 [(2126,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 2564 [(1942,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2565 [(2197,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2566 [(2381,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2567 [(2201,[tN 0 m0]),(639,[tN 0 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 2568 [(2385,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2569 [(2127,[tN 0 m0]),(639,[tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2570 [(1944,[tN 0 m0]),(639,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2571 [(2205,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 2572 [(2387,[tN 0 m0]),(639,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2573 [(2129,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2574 [(2130,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2575 [(2207,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 2576 [(2391,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 2577 [(1947,[tN 0 m0]),(639,[tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2578 [(2209,[tN 0 m0]),(639,[tP 1 (m2 1 2 3 1)])],
  .comb 2579 [(2393,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 2580 [(1951,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2581 [(2056,[tN 0 m0]),(639,[tN 0 (m2 0 1 2 2)])],
  .comb 2582 [(2018,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2583 [(1882,[tN 0 m0]),(639,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 2584 [(2218,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2585 [(2219,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2586 [(1962,[tN 0 m0]),(639,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2587 [(1921,[tN 0 m0]),(639,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 2588 [(2401,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])],
  .comb 2589 [(2223,[tN 0 m0]),(639,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2590 [(1933,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m2 1 3 3 1),tN 1 (m3 1 2 2 1 3 1)])],
  .comb 2591 [(2403,[tN 0 m0]),(639,[tN 1 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 2592 [(2226,[tN 0 m0]),(639,[tN 1 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m2 0 1 2 3)])],
  .comb 2593 [(2230,[tN 0 m0]),(639,[tN 0 (m3 0 1 1 3 2 2),tN 0 (m3 0 1 1 2 2 3),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2594 [(2410,[tN 0 m0]),(639,[tP 1 (m3 0 2 1 1 2 3),tP 1 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2595 [(2238,[tN 0 m0]),(639,[tN 1 (m3 0 1 1 2 2 2),tN 1 (m3 0 1 1 1 2 3),tN 0 (m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 2596 [(2239,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2597 [(2122,[tN 0 m0]),(639,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 1 3 2 1 3 1),tN 0 (m2 1 3 3 2)])],
  .comb 2598 [(2241,[tN 0 m0]),(639,[tP 1 (m2 1 3 2 1),tP 1 (m2 1 2 2 2),tP 1 (m3 1 2 2 1 3 1)])],
  .comb 2599 [(1117,[tN 0 m0]),(639,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 1 3 2 1 3 1),tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 2600 [(1543,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m2 1 3 2 2),tP 1 (m2 1 2 2 3)])],
  .comb 2601 [(2083,[tN 0 m0]),(639,[tP 1 (m3 0 1 1 1 2 2),tP 1 (m2 1 2 2 2),tP 1 (m2 1 1 2 3)])],
  .comb 2602 [(1147,[tN 0 m0]),(639,[tP 1 (m3 0 2 2 2 3 2),tP 2 (m4 0 1 1 1 2 2 3 2),tP 2 (m4 0 1 1 1 2 1 3 3)])],
  .comb 2603 [(2415,[tN 0 m0]),(639,[tN 1 (m4 0 3 1 1 2 1 3 1),tN 1 (m4 0 2 1 2 2 1 3 1),tN 0 (m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) sub99 = true := by decide +kernel

def stepChunk4 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step4_ok : checkStepChunk bank (deg3Guards 0) stepChunk4 = true := by
  unfold stepChunk4 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
