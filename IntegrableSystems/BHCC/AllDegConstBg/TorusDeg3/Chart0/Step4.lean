module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step4_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step4_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step4_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step4_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step4_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step4_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step4_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step4_sub0 : List BankStep := [
  .comb 2204 [(1776,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2205 [(1872,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])],
  .comb 2206 [(1778,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 3 1)])],
  .comb 2207 [(1875,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub0 = true := by decide +kernel

def _p_Chart0_Step4_sub1 : List BankStep := [
  .comb 2208 [(1811,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 2 3 1)])],
  .comb 2209 [(1949,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])],
  .comb 2210 [(1813,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 1)])],
  .comb 2211 [(1814,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub1 = true := by decide +kernel

def _p_Chart0_Step4_sub2 : List BankStep := [
  .comb 2212 [(1752,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 1)])],
  .comb 2213 [(1880,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 2 2 1)])],
  .comb 2214 [(1846,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 1 3 2)])],
  .comb 2215 [(1883,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub2 = true := by decide +kernel

def _p_Chart0_Step4_sub3 : List BankStep := [
  .comb 2216 [(1884,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 2 2 2)])],
  .comb 2217 [(1789,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 2 3 1)])],
  .comb 2218 [(2143,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 1 3 1)])],
  .comb 2219 [(1759,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub3 = true := by decide +kernel

def _p_Chart0_Step4_sub4 : List BankStep := [
  .comb 2220 [(1860,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m2 1 1 3 3)])],
  .comb 2221 [(1864,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 1 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 2)])],
  .comb 2222 [(2158,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 2 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 2 1 3 2)])],
  .comb 2223 [(2159,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub4 = true := by decide +kernel

def _p_Chart0_Step4_sub5 : List BankStep := [
  .comb 2224 [(1899,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])],
  .comb 2225 [(1009,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 1)])],
  .comb 2226 [(1012,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])],
  .comb 2227 [(1020,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub5 = true := by decide +kernel

def _p_Chart0_Step4_sub6 : List BankStep := [
  .comb 2228 [(1024,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 3 3)])],
  .comb 2229 [(1028,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2230 [(1032,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 1)])],
  .comb 2231 [(1048,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub6 = true := by decide +kernel

def _p_Chart0_Step4_sub7 : List BankStep := [
  .comb 2232 [(1052,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 3 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 2 3 1)])],
  .comb 2233 [(1866,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 1 3 3)])],
  .comb 2234 [(1604,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 3 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2235 [(2082,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub7 = true := by decide +kernel

def _p_Chart0_Step4_sub8 : List BankStep := [
  .comb 2236 [(1939,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2237 [(1083,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 2 3 3)])],
  .comb 2238 [(1086,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 2 1 1 2 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m2 0 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 2 3 1)])],
  .comb 2239 [(1605,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub8 = true := by decide +kernel

def _p_Chart0_Step4_sub9 : List BankStep := [
  .comb 2240 [(2007,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])],
  .comb 2241 [(1975,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2242 [(1152,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 1 2 2 1 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m2 1 2 3 3)])],
  .comb 2243 [(1902,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub9 = true := by decide +kernel

def _p_Chart0_Step4_sub10 : List BankStep := [
  .comb 2244 [(2049,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2)])],
  .comb 2245 [(1941,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])],
  .comb 2246 [(1977,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 2 2)])],
  .comb 2247 [(2123,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub10 = true := by decide +kernel

def _p_Chart0_Step4_sub11 : List BankStep := [
  .comb 2248 [(2124,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2249 [(2125,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 1)])],
  .comb 2250 [(1549,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2251 [(1550,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub11 = true := by decide +kernel

def _p_Chart0_Step4_sub12 : List BankStep := [
  .comb 2252 [(1551,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2253 [(1483,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2254 [(1484,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2255 [(1486,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub12 = true := by decide +kernel

def _p_Chart0_Step4_sub13 : List BankStep := [
  .comb 2256 [(1808,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 3 2)])],
  .comb 2257 [(1873,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 2 1)])],
  .comb 2258 [(1809,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 3 2)])],
  .comb 2259 [(1777,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub13 = true := by decide +kernel

def _p_Chart0_Step4_sub14 : List BankStep := [
  .comb 2260 [(1749,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 3 3 2)])],
  .comb 2261 [(1874,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 1 2 1)])],
  .comb 2262 [(1815,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 3 1)])],
  .comb 2263 [(1879,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub14 = true := by decide +kernel

def _p_Chart0_Step4_sub15 : List BankStep := [
  .comb 2264 [(1845,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 1 1 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 1 1 2 1 3 4)])],
  .comb 2265 [(2137,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 2 1 3 4)])],
  .comb 2266 [(1562,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2267 [(1497,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub15 = true := by decide +kernel

def _p_Chart0_Step4_sub16 : List BankStep := [
  .comb 2268 [(1232,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2269 [(1233,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2270 [(1689,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2271 [(1623,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub16 = true := by decide +kernel

def _p_Chart0_Step4_sub17 : List BankStep := [
  .comb 2272 [(1563,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 2)])],
  .comb 2273 [(2138,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2274 [(1959,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2275 [(1261,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub17 = true := by decide +kernel

def _p_Chart0_Step4_sub18 : List BankStep := [
  .comb 2276 [(1262,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2277 [(2141,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2278 [(2065,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2279 [(1272,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub18 = true := by decide +kernel

def _p_Chart0_Step4_sub19 : List BankStep := [
  .comb 2280 [(1273,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 4)])],
  .comb 2281 [(1274,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 2)])],
  .comb 2282 [(1275,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2283 [(1276,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 2 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub19 = true := by decide +kernel

def _p_Chart0_Step4_sub20 : List BankStep := [
  .comb 2284 [(1277,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2285 [(1286,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 3 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 1 2 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 1 2 2 1 3 4)])],
  .comb 2286 [(1628,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 4)])],
  .comb 2287 [(1629,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub20 = true := by decide +kernel

def _p_Chart0_Step4_sub21 : List BankStep := [
  .comb 2288 [(1499,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 3)])],
  .comb 2289 [(2142,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 3)])],
  .comb 2290 [(1292,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 4 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 3 2 2 3 2)])],
  .comb 2291 [(1697,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub21 = true := by decide +kernel

def _p_Chart0_Step4_sub22 : List BankStep := [
  .comb 2292 [(1698,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2293 [(1699,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2294 [(1501,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 4 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 1)])],
  .comb 2295 [(1306,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 2 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub22 = true := by decide +kernel

def _p_Chart0_Step4_sub23 : List BankStep := [
  .comb 2296 [(1503,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 3)])],
  .comb 2297 [(1995,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 3)])],
  .comb 2298 [(1310,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 2 3 2)])],
  .comb 2299 [(1505,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub23 = true := by decide +kernel

def _p_Chart0_Step4_sub24 : List BankStep := [
  .comb 2300 [(1332,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 2)])],
  .comb 2301 [(1333,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2302 [(1572,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 2)])],
  .comb 2303 [(1708,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub24 = true := by decide +kernel

def _p_Chart0_Step4_sub25 : List BankStep := [
  .comb 2304 [(1574,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 2)])],
  .comb 2305 [(1824,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2306 [(1762,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 1)])],
  .comb 2307 [(1792,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub25 = true := by decide +kernel

def _p_Chart0_Step4_sub26 : List BankStep := [
  .comb 2308 [(1892,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 1)])],
  .comb 2309 [(1382,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 3 3)])],
  .comb 2310 [(1387,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 3 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2311 [(1392,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub26 = true := by decide +kernel

def _p_Chart0_Step4_sub27 : List BankStep := [
  .comb 2312 [(1397,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 4)])],
  .comb 2313 [(1711,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 4)])],
  .comb 2314 [(1641,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 4)])],
  .comb 2315 [(1400,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub27 = true := by decide +kernel

def _p_Chart0_Step4_sub28 : List BankStep := [
  .comb 2316 [(1642,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2317 [(1404,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 4 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 3 2 2 3 2)])],
  .comb 2318 [(1713,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 4 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 2)])],
  .comb 2319 [(1415,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 3 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub28 = true := by decide +kernel

def _p_Chart0_Step4_sub29 : List BankStep := [
  .comb 2320 [(1417,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 3 2 2 3 2)])],
  .comb 2321 [(1419,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 2)])],
  .comb 2322 [(1647,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 2)])],
  .comb 2323 [(1584,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 3 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub29 = true := by decide +kernel

def _p_Chart0_Step4_sub30 : List BankStep := [
  .comb 2324 [(1720,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2325 [(1896,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2326 [(1828,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2327 [(2113,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub30 = true := by decide +kernel

def _p_Chart0_Step4_sub31 : List BankStep := [
  .comb 2328 [(2038,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 3 2)])],
  .comb 2329 [(2040,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 3 2)])],
  .comb 2330 [(2114,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2331 [(1592,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub31 = true := by decide +kernel

def _p_Chart0_Step4_sub32 : List BankStep := [
  .comb 2332 [(1593,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2333 [(1594,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 1)])],
  .comb 2334 [(1528,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 3 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 3 2 1 3 1)])],
  .comb 2335 [(1529,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub32 = true := by decide +kernel

def _p_Chart0_Step4_sub33 : List BankStep := [
  .comb 2336 [(1530,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 3 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2337 [(1455,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 4)])],
  .comb 2338 [(1456,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2)])],
  .comb 2339 [(1459,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 3 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 4 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 3 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 3 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub33 = true := by decide +kernel

def _p_Chart0_Step4_sub34 : List BankStep := [
  .comb 2340 [(1731,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 3 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 4 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 4)])],
  .comb 2341 [(1732,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 3 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 3 2 3 3 2)])],
  .comb 2342 [(1464,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 4 1 3 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 4 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 3 2 2 3 2)])],
  .comb 2343 [(1535,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 4 1 3 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 4 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub34 = true := by decide +kernel

def _p_Chart0_Step4_sub35 : List BankStep := [
  .comb 2344 [(1660,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 3),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 4)])],
  .comb 2345 [(1661,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 4 1 1 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 3 1 1 2 4 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 2)])],
  .comb 2346 [(1599,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 4 1 2 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 3 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 3 2 1 3 2)])],
  .comb 2347 [(1733,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 4 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 3),_p_Chart0_Step4_tP 4 (_p_Chart0_Step4_m3 0 1 1 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub35 = true := by decide +kernel

def _p_Chart0_Step4_sub36 : List BankStep := [
  .comb 2348 [(1735,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 4 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 2 2)])],
  .comb 2349 [(1831,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 1 3 3 2)])],
  .comb 2350 [(2120,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(625,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 4 1 2)])],
  .comb 2351 [(637,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub36 = true := by decide +kernel

def _p_Chart0_Step4_sub37 : List BankStep := [
  .comb 2352 [(663,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 1 3 1)])],
  .comb 2353 [(679,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 2 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 1 1 2 1 3 1)])],
  .comb 2354 [(701,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 3 3 1)])],
  .comb 2355 [(704,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub37 = true := by decide +kernel

def _p_Chart0_Step4_sub38 : List BankStep := [
  .comb 2356 [(737,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2357 [(782,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 2 3 1)])],
  .comb 2358 [(785,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2359 [(2035,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub38 = true := by decide +kernel

def _p_Chart0_Step4_sub39 : List BankStep := [
  .comb 2360 [(2036,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 2 1 1)])],
  .comb 2361 [(1644,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2362 [(1514,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2363 [(2180,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub39 = true := by decide +kernel

def _p_Chart0_Step4_sub40 : List BankStep := [
  .comb 2364 [(1857,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 2 3 1)])],
  .comb 2365 [(1797,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 2)])],
  .comb 2366 [(2186,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 2 2 3 2)])],
  .comb 2367 [(1930,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub40 = true := by decide +kernel

def _p_Chart0_Step4_sub41 : List BankStep := [
  .comb 2368 [(1931,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2369 [(2042,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])],
  .comb 2370 [(2043,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2371 [(1973,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub41 = true := by decide +kernel

def _p_Chart0_Step4_sub42 : List BankStep := [
  .comb 2372 [(2076,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 2)])],
  .comb 2373 [(1974,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 1)])],
  .comb 2374 [(2046,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 3 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 1)])],
  .comb 2375 [(1832,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub42 = true := by decide +kernel

def _p_Chart0_Step4_sub43 : List BankStep := [
  .comb 2376 [(894,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 1 3 2)])],
  .comb 2377 [(2191,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2378 [(1838,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2379 [(1903,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub43 = true := by decide +kernel

def _p_Chart0_Step4_sub44 : List BankStep := [
  .comb 2380 [(2196,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2381 [(2010,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2382 [(1839,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 2)])],
  .comb 2383 [(1905,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub44 = true := by decide +kernel

def _p_Chart0_Step4_sub45 : List BankStep := [
  .comb 2384 [(2200,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 1 3 1)])],
  .comb 2385 [(2011,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2386 [(2204,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2387 [(2012,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub45 = true := by decide +kernel

def _p_Chart0_Step4_sub46 : List BankStep := [
  .comb 2388 [(1840,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])],
  .comb 2389 [(1842,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2390 [(2206,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 3 1)])],
  .comb 2391 [(2013,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub46 = true := by decide +kernel

def _p_Chart0_Step4_sub47 : List BankStep := [
  .comb 2392 [(2208,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 3 1)])],
  .comb 2393 [(2015,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])],
  .comb 2394 [(1913,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 1)])],
  .comb 2395 [(2020,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub47 = true := by decide +kernel

def _p_Chart0_Step4_sub48 : List BankStep := [
  .comb 2396 [(2214,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 2)])],
  .comb 2397 [(1817,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2398 [(1788,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 2 3 1)])],
  .comb 2399 [(1920,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub48 = true := by decide +kernel

def _p_Chart0_Step4_sub49 : List BankStep := [
  .comb 2400 [(2028,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 1)])],
  .comb 2401 [(1964,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])],
  .comb 2402 [(2221,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2403 [(1935,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub49 = true := by decide +kernel

def _p_Chart0_Step4_sub50 : List BankStep := [
  .comb 2404 [(1006,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2405 [(2225,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m2 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 1 2 3)])],
  .comb 2406 [(1016,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 2 3 3)])],
  .comb 2407 [(2229,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub50 = true := by decide +kernel

def _p_Chart0_Step4_sub51 : List BankStep := [
  .comb 2408 [(1044,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 2 2 3 3)])],
  .comb 2409 [(2232,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 2 2 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 2 3 1)])],
  .comb 2410 [(1739,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2411 [(2234,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub51 = true := by decide +kernel

def _p_Chart0_Step4_sub52 : List BankStep := [
  .comb 2412 [(2121,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 1 3 2)])],
  .comb 2413 [(2236,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2414 [(1121,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 2 3 1)])],
  .comb 2415 [(1149,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub52 = true := by decide +kernel

def _p_Chart0_Step4_sub53 : List BankStep := [
  .comb 2416 [(2243,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])],
  .comb 2417 [(2084,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])],
  .comb 2418 [(2245,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 2 3 1)])],
  .comb 2419 [(2247,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub53 = true := by decide +kernel

def _p_Chart0_Step4_sub54 : List BankStep := [
  .comb 2420 [(1978,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 1)])],
  .comb 2421 [(1943,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2)])],
  .comb 2422 [(2253,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2423 [(2255,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub54 = true := by decide +kernel

def _p_Chart0_Step4_sub55 : List BankStep := [
  .comb 2424 [(1610,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2425 [(1611,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2426 [(1487,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2427 [(1906,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub55 = true := by decide +kernel

def _p_Chart0_Step4_sub56 : List BankStep := [
  .comb 2428 [(1841,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 2 1 3 3)])],
  .comb 2429 [(1907,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 1 3 2)])],
  .comb 2430 [(2259,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 2 1)])],
  .comb 2431 [(1843,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub56 = true := by decide +kernel

def _p_Chart0_Step4_sub57 : List BankStep := [
  .comb 2432 [(1844,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 2 1 3 2)])],
  .comb 2433 [(1909,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 3 3 2)])],
  .comb 2434 [(2016,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 3 1 1)])],
  .comb 2435 [(1911,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub57 = true := by decide +kernel

def _p_Chart0_Step4_sub58 : List BankStep := [
  .comb 2436 [(2019,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 3 3 1)])],
  .comb 2437 [(1783,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 4 3 1)])],
  .comb 2438 [(1957,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2439 [(1816,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 3 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub58 = true := by decide +kernel

def _p_Chart0_Step4_sub59 : List BankStep := [
  .comb 2440 [(1622,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 2)])],
  .comb 2441 [(2267,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2442 [(1231,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1)])],
  .comb 2443 [(2269,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub59 = true := by decide +kernel

def _p_Chart0_Step4_sub60 : List BankStep := [
  .comb 2444 [(1235,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2445 [(1238,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 4 3 1)])],
  .comb 2446 [(1690,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2447 [(2271,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 4 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub60 = true := by decide +kernel

def _p_Chart0_Step4_sub61 : List BankStep := [
  .comb 2448 [(1625,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 2 3 2)])],
  .comb 2449 [(2272,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2450 [(2273,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 2 3 2)])],
  .comb 2451 [(2139,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub61 = true := by decide +kernel

def _p_Chart0_Step4_sub62 : List BankStep := [
  .comb 2452 [(2099,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 3)])],
  .comb 2453 [(1263,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2454 [(2102,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 2)])],
  .comb 2455 [(1271,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub62 = true := by decide +kernel

def _p_Chart0_Step4_sub63 : List BankStep := [
  .comb 2456 [(2283,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 4 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 2)])],
  .comb 2457 [(1279,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2458 [(1280,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 1)])],
  .comb 2459 [(1281,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub63 = true := by decide +kernel

def _p_Chart0_Step4_sub64 : List BankStep := [
  .comb 2460 [(1288,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 4 3 2)])],
  .comb 2461 [(2287,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2462 [(1565,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2463 [(1700,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub64 = true := by decide +kernel

def _p_Chart0_Step4_sub65 : List BankStep := [
  .comb 2464 [(1701,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2465 [(1702,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2466 [(1500,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1)])],
  .comb 2467 [(2103,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub65 = true := by decide +kernel

def _p_Chart0_Step4_sub66 : List BankStep := [
  .comb 2468 [(1633,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2469 [(2145,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])],
  .comb 2470 [(1318,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2471 [(1320,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub66 = true := by decide +kernel

def _p_Chart0_Step4_sub67 : List BankStep := [
  .comb 2472 [(1508,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 4 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 2 2 2)])],
  .comb 2473 [(1331,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 3)])],
  .comb 2474 [(2300,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 3 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 4 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 2)])],
  .comb 2475 [(1335,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub67 = true := by decide +kernel

def _p_Chart0_Step4_sub68 : List BankStep := [
  .comb 2476 [(1571,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 3)])],
  .comb 2477 [(1511,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 2)])],
  .comb 2478 [(2302,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 3 2 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 2)])],
  .comb 2479 [(2107,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub68 = true := by decide +kernel

def _p_Chart0_Step4_sub69 : List BankStep := [
  .comb 2480 [(1709,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2)])],
  .comb 2481 [(1638,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 2 3 2)])],
  .comb 2482 [(2147,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 2 3 2)])],
  .comb 2483 [(1926,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub69 = true := by decide +kernel

def _p_Chart0_Step4_sub70 : List BankStep := [
  .comb 2484 [(2307,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 1)])],
  .comb 2485 [(2033,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 1 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 1)])],
  .comb 2486 [(2034,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2487 [(1377,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub70 = true := by decide +kernel

def _p_Chart0_Step4_sub71 : List BankStep := [
  .comb 2488 [(2310,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 3 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 1)])],
  .comb 2489 [(1390,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1)])],
  .comb 2490 [(1391,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1)])],
  .comb 2491 [(2311,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub71 = true := by decide +kernel

def _p_Chart0_Step4_sub72 : List BankStep := [
  .comb 2492 [(1395,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 2)])],
  .comb 2493 [(1396,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 2)])],
  .comb 2494 [(2315,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2)])],
  .comb 2495 [(1712,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub72 = true := by decide +kernel

def _p_Chart0_Step4_sub73 : List BankStep := [
  .comb 2496 [(2316,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2497 [(1578,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 2)])],
  .comb 2498 [(1579,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 4 1 1 2 1 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 2)])],
  .comb 2499 [(1516,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub73 = true := by decide +kernel

def _p_Chart0_Step4_sub74 : List BankStep := [
  .comb 2500 [(1518,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 1)])],
  .comb 2501 [(1414,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 2 3 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 3)])],
  .comb 2502 [(2320,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 3 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2)])],
  .comb 2503 [(2321,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub74 = true := by decide +kernel

def _p_Chart0_Step4_sub75 : List BankStep := [
  .comb 2504 [(2323,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 3 1 2 2 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 3 1 2 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 2 1 3 2 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 2 1 3 3 1)])],
  .comb 2505 [(2324,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 3 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2506 [(2325,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2507 [(2074,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub75 = true := by decide +kernel

def _p_Chart0_Step4_sub76 : List BankStep := [
  .comb 2508 [(2075,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 2)])],
  .comb 2509 [(2328,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2510 [(1929,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 3 2)])],
  .comb 2511 [(2329,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub76 = true := by decide +kernel

def _p_Chart0_Step4_sub77 : List BankStep := [
  .comb 2512 [(1656,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 3 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 2 2 2 3 3)])],
  .comb 2513 [(1657,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 2 3 2)])],
  .comb 2514 [(1658,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 2)])],
  .comb 2515 [(2334,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 3 1 2 2 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 2 1 3 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub77 = true := by decide +kernel

def _p_Chart0_Step4_sub78 : List BankStep := [
  .comb 2516 [(2335,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 1)])],
  .comb 2517 [(2336,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2518 [(1454,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 4 3 1)])],
  .comb 2519 [(2338,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 4 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub78 = true := by decide +kernel

def _p_Chart0_Step4_sub79 : List BankStep := [
  .comb 2520 [(1457,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 2 2 3 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 4 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 4)])],
  .comb 2521 [(1730,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 3 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 2 2 3 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 4 3 3),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 4)])],
  .comb 2522 [(2341,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 3 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 4 2 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 3 2 4 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 1 1 3 2 3 3 2)])],
  .comb 2523 [(1463,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub79 = true := by decide +kernel

def _p_Chart0_Step4_sub80 : List BankStep := [
  .comb 2524 [(1533,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 4 3 1)])],
  .comb 2525 [(1469,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 2 3 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 4 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 3)])],
  .comb 2526 [(2345,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 4 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 2)])],
  .comb 2527 [(1598,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 4 1 1 2 1 3 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 1 3 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 1 2 3 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 3 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub80 = true := by decide +kernel

def _p_Chart0_Step4_sub81 : List BankStep := [
  .comb 2528 [(2346,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 4 1 2 2 2 3 1),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 3 1 3 2 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 3 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 3 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 3 1 2 2 2 3 2)])],
  .comb 2529 [(1600,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 4 1 1 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 1 2 2 1)])],
  .comb 2530 [(1734,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 3 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 4 3 1)])],
  .comb 2531 [(2080,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub81 = true := by decide +kernel

def _p_Chart0_Step4_sub82 : List BankStep := [
  .comb 2532 [(1937,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0]),(635,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 3 2 1 3 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m2 0 3 3 3)])],
  .comb 2533 [(641,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 _p_Chart0_Step4_m0])],
  .comb 2534 [(665,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 1 3 1)])],
  .comb 2535 [(667,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub82 = true := by decide +kernel

def _p_Chart0_Step4_sub83 : List BankStep := [
  .comb 2536 [(676,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m1 3 1)])],
  .comb 2537 [(680,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 1 2 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m3 0 1 2 1 3 1)])],
  .comb 2538 [(686,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 2 3 1)])],
  .comb 2539 [(707,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub83 = true := by decide +kernel

def _p_Chart0_Step4_sub84 : List BankStep := [
  .comb 2540 [(710,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2541 [(1693,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2542 [(758,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 1 3 1)])],
  .comb 2543 [(761,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub84 = true := by decide +kernel

def _p_Chart0_Step4_sub85 : List BankStep := [
  .comb 2544 [(2144,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 2 2 3 1)])],
  .comb 2545 [(788,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2546 [(1963,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 1 3 1)])],
  .comb 2547 [(1509,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub85 = true := by decide +kernel

def _p_Chart0_Step4_sub86 : List BankStep := [
  .comb 2548 [(1894,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 2 2 1)])],
  .comb 2549 [(2037,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 2 1 1)])],
  .comb 2550 [(1714,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2551 [(1515,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub86 = true := by decide +kernel

def _p_Chart0_Step4_sub87 : List BankStep := [
  .comb 2552 [(1798,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 2)])],
  .comb 2553 [(2152,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2554 [(1897,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 2 2 3 2)])],
  .comb 2555 [(2187,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub87 = true := by decide +kernel

def _p_Chart0_Step4_sub88 : List BankStep := [
  .comb 2556 [(2369,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])],
  .comb 2557 [(2044,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])],
  .comb 2558 [(2371,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 1 3 1)])],
  .comb 2559 [(2000,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub88 = true := by decide +kernel

def _p_Chart0_Step4_sub89 : List BankStep := [
  .comb 2560 [(2045,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 0 1 1 1)])],
  .comb 2561 [(1938,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 2 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 3 1)])],
  .comb 2562 [(2192,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2563 [(2126,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub89 = true := by decide +kernel

def _p_Chart0_Step4_sub90 : List BankStep := [
  .comb 2564 [(1942,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])],
  .comb 2565 [(2197,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2566 [(2381,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1)])],
  .comb 2567 [(2201,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub90 = true := by decide +kernel

def _p_Chart0_Step4_sub91 : List BankStep := [
  .comb 2568 [(2385,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2569 [(2127,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 1 3 2)])],
  .comb 2570 [(1944,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 2 3 1)])],
  .comb 2571 [(2205,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub91 = true := by decide +kernel

def _p_Chart0_Step4_sub92 : List BankStep := [
  .comb 2572 [(2387,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])],
  .comb 2573 [(2129,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])],
  .comb 2574 [(2130,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1)])],
  .comb 2575 [(2207,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub92 = true := by decide +kernel

def _p_Chart0_Step4_sub93 : List BankStep := [
  .comb 2576 [(2391,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 3 1)])],
  .comb 2577 [(1947,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 1 3 1)])],
  .comb 2578 [(2209,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 3 1)])],
  .comb 2579 [(2393,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub93 = true := by decide +kernel

def _p_Chart0_Step4_sub94 : List BankStep := [
  .comb 2580 [(1951,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2)])],
  .comb 2581 [(2056,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 1 2 2)])],
  .comb 2582 [(2018,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 1)])],
  .comb 2583 [(1882,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub94 = true := by decide +kernel

def _p_Chart0_Step4_sub95 : List BankStep := [
  .comb 2584 [(2218,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 2)])],
  .comb 2585 [(2219,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 2 1 3 1)])],
  .comb 2586 [(1962,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1)])],
  .comb 2587 [(1921,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub95 = true := by decide +kernel

def _p_Chart0_Step4_sub96 : List BankStep := [
  .comb 2588 [(2401,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])],
  .comb 2589 [(2223,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 1 2 2 3 1)])],
  .comb 2590 [(1933,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 1 2 2 1 3 1)])],
  .comb 2591 [(2403,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub96 = true := by decide +kernel

def _p_Chart0_Step4_sub97 : List BankStep := [
  .comb 2592 [(2226,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 0 1 2 3)])],
  .comb 2593 [(2230,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 3 2 2),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2594 [(2410,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 1 1 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 3),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 2 3 1)])],
  .comb 2595 [(2238,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 1 2 2 2),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m3 0 1 1 1 2 3),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub97 = true := by decide +kernel

def _p_Chart0_Step4_sub98 : List BankStep := [
  .comb 2596 [(2239,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 3 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1)])],
  .comb 2597 [(2122,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 1 3 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m2 1 3 3 2)])],
  .comb 2598 [(2241,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 3 2 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 1 3 1)])],
  .comb 2599 [(1117,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 3 2 1 3 1),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub98 = true := by decide +kernel

def _p_Chart0_Step4_sub99 : List BankStep := [
  .comb 2600 [(1543,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 3 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 2 3)])],
  .comb 2601 [(2083,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 1 1 1 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 2 2 2),_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m2 1 1 2 3)])],
  .comb 2602 [(1147,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tP 1 (_p_Chart0_Step4_m3 0 2 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 2 3 2),_p_Chart0_Step4_tP 2 (_p_Chart0_Step4_m4 0 1 1 1 2 1 3 3)])],
  .comb 2603 [(2415,[_p_Chart0_Step4_tN 0 _p_Chart0_Step4_m0]),(639,[_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 3 1 1 2 1 3 1),_p_Chart0_Step4_tN 1 (_p_Chart0_Step4_m4 0 2 1 2 2 1 3 1),_p_Chart0_Step4_tN 0 (_p_Chart0_Step4_m3 0 2 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step4_sub99 = true := by decide +kernel

def stepChunk4 : List BankStep := _p_Chart0_Step4_sub0 ++ _p_Chart0_Step4_sub1 ++ _p_Chart0_Step4_sub2 ++ _p_Chart0_Step4_sub3 ++ _p_Chart0_Step4_sub4 ++ _p_Chart0_Step4_sub5 ++ _p_Chart0_Step4_sub6 ++ _p_Chart0_Step4_sub7 ++ _p_Chart0_Step4_sub8 ++ _p_Chart0_Step4_sub9 ++ _p_Chart0_Step4_sub10 ++ _p_Chart0_Step4_sub11 ++ _p_Chart0_Step4_sub12 ++ _p_Chart0_Step4_sub13 ++ _p_Chart0_Step4_sub14 ++ _p_Chart0_Step4_sub15 ++ _p_Chart0_Step4_sub16 ++ _p_Chart0_Step4_sub17 ++ _p_Chart0_Step4_sub18 ++ _p_Chart0_Step4_sub19 ++ _p_Chart0_Step4_sub20 ++ _p_Chart0_Step4_sub21 ++ _p_Chart0_Step4_sub22 ++ _p_Chart0_Step4_sub23 ++ _p_Chart0_Step4_sub24 ++ _p_Chart0_Step4_sub25 ++ _p_Chart0_Step4_sub26 ++ _p_Chart0_Step4_sub27 ++ _p_Chart0_Step4_sub28 ++ _p_Chart0_Step4_sub29 ++ _p_Chart0_Step4_sub30 ++ _p_Chart0_Step4_sub31 ++ _p_Chart0_Step4_sub32 ++ _p_Chart0_Step4_sub33 ++ _p_Chart0_Step4_sub34 ++ _p_Chart0_Step4_sub35 ++ _p_Chart0_Step4_sub36 ++ _p_Chart0_Step4_sub37 ++ _p_Chart0_Step4_sub38 ++ _p_Chart0_Step4_sub39 ++ _p_Chart0_Step4_sub40 ++ _p_Chart0_Step4_sub41 ++ _p_Chart0_Step4_sub42 ++ _p_Chart0_Step4_sub43 ++ _p_Chart0_Step4_sub44 ++ _p_Chart0_Step4_sub45 ++ _p_Chart0_Step4_sub46 ++ _p_Chart0_Step4_sub47 ++ _p_Chart0_Step4_sub48 ++ _p_Chart0_Step4_sub49 ++ _p_Chart0_Step4_sub50 ++ _p_Chart0_Step4_sub51 ++ _p_Chart0_Step4_sub52 ++ _p_Chart0_Step4_sub53 ++ _p_Chart0_Step4_sub54 ++ _p_Chart0_Step4_sub55 ++ _p_Chart0_Step4_sub56 ++ _p_Chart0_Step4_sub57 ++ _p_Chart0_Step4_sub58 ++ _p_Chart0_Step4_sub59 ++ _p_Chart0_Step4_sub60 ++ _p_Chart0_Step4_sub61 ++ _p_Chart0_Step4_sub62 ++ _p_Chart0_Step4_sub63 ++ _p_Chart0_Step4_sub64 ++ _p_Chart0_Step4_sub65 ++ _p_Chart0_Step4_sub66 ++ _p_Chart0_Step4_sub67 ++ _p_Chart0_Step4_sub68 ++ _p_Chart0_Step4_sub69 ++ _p_Chart0_Step4_sub70 ++ _p_Chart0_Step4_sub71 ++ _p_Chart0_Step4_sub72 ++ _p_Chart0_Step4_sub73 ++ _p_Chart0_Step4_sub74 ++ _p_Chart0_Step4_sub75 ++ _p_Chart0_Step4_sub76 ++ _p_Chart0_Step4_sub77 ++ _p_Chart0_Step4_sub78 ++ _p_Chart0_Step4_sub79 ++ _p_Chart0_Step4_sub80 ++ _p_Chart0_Step4_sub81 ++ _p_Chart0_Step4_sub82 ++ _p_Chart0_Step4_sub83 ++ _p_Chart0_Step4_sub84 ++ _p_Chart0_Step4_sub85 ++ _p_Chart0_Step4_sub86 ++ _p_Chart0_Step4_sub87 ++ _p_Chart0_Step4_sub88 ++ _p_Chart0_Step4_sub89 ++ _p_Chart0_Step4_sub90 ++ _p_Chart0_Step4_sub91 ++ _p_Chart0_Step4_sub92 ++ _p_Chart0_Step4_sub93 ++ _p_Chart0_Step4_sub94 ++ _p_Chart0_Step4_sub95 ++ _p_Chart0_Step4_sub96 ++ _p_Chart0_Step4_sub97 ++ _p_Chart0_Step4_sub98 ++ _p_Chart0_Step4_sub99

theorem step4_ok : checkStepChunk bank (deg3Guards 0) stepChunk4 = true := by
  unfold stepChunk4 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
