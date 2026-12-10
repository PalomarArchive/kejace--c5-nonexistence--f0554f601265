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
  .comb 2243 [(2197,[tP 1 m0]),(682,[tN 0 (m2 0 1 3 1)])],
  .comb 2244 [(2096,[tP 1 m0]),(682,[tP 1 (m2 1 1 3 1)])],
  .comb 2245 [(2139,[tP 1 m0]),(682,[tP 2 (m3 1 2 2 2 3 1),tP 2 (m3 1 1 2 3 3 1),tP 1 (m3 1 1 2 2 3 2)])],
  .comb 2246 [(2202,[tP 1 m0]),(682,[tN 1 (m4 0 2 1 1 2 1 3 1),tN 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 1) sub0 = true := by decide +kernel

private def sub1 : List BankStep := [
  .comb 2247 [(2203,[tP 1 m0]),(682,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2248 [(2204,[tP 1 m0]),(682,[tN 0 (m2 0 1 1 1),tN 0 (m1 1 2)])],
  .comb 2249 [(2152,[tP 1 m0]),(682,[tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2250 [(2153,[tP 1 m0]),(682,[tP 1 (m3 0 2 1 1 3 2),tP 1 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 1) sub1 = true := by decide +kernel

private def sub2 : List BankStep := [
  .comb 2251 [(2206,[tP 1 m0]),(682,[tP 1 (m1 1 2)])],
  .comb 2252 [(2101,[tP 1 m0]),(682,[tP 1 (m2 1 1 2 1)])],
  .comb 2253 [(2209,[tP 1 m0]),(682,[tN 0 (m2 0 1 1 1)])],
  .comb 2254 [(1891,[tP 1 m0]),(682,[tP 1 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 1) sub2 = true := by decide +kernel

private def sub3 : List BankStep := [
  .comb 2255 [(1823,[tP 1 m0]),(682,[tN 0 (m2 0 1 3 1)])],
  .comb 2256 [(1588,[tP 1 m0]),(682,[tN 0 (m2 2 1 3 1)])],
  .comb 2257 [(911,[tP 1 m0]),(682,[tP 1 (m2 1 1 2 1)])],
  .comb 2258 [(915,[tP 1 m0]),(682,[tP 1 (m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 1) sub3 = true := by decide +kernel

private def sub4 : List BankStep := [
  .comb 2259 [(1662,[tP 1 m0]),(682,[tP 1 (m3 0 3 1 1 3 1),tP 1 (m3 0 2 1 2 3 1)])],
  .comb 2260 [(2173,[tP 1 m0]),(682,[tN 0 (m3 1 1 2 1 3 1),tN 0 (m2 2 2 3 1),tN 0 (m2 2 1 3 2)])],
  .comb 2261 [(2177,[tP 1 m0]),(682,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2262 [(2222,[tP 1 m0]),(682,[tN 0 (m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 1) sub4 = true := by decide +kernel

private def sub5 : List BankStep := [
  .comb 2263 [(1896,[tN 0 m0]),(662,[tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2264 [(1897,[tN 0 m0]),(662,[tN 0 (m2 0 1 2 1)])],
  .comb 2265 [(944,[tN 0 m0]),(662,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2266 [(963,[tN 0 m0]),(662,[tP 1 (m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 1) sub5 = true := by decide +kernel

private def sub6 : List BankStep := [
  .comb 2267 [(1256,[tN 0 m0]),(662,[tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2268 [(1615,[tN 0 m0]),(662,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2269 [(1804,[tN 0 m0]),(662,[tP 1 (m2 0 1 3 1)])],
  .comb 2270 [(1551,[tN 0 m0]),(662,[tP 1 (m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 1) sub6 = true := by decide +kernel

private def sub7 : List BankStep := [
  .comb 2271 [(1262,[tN 0 m0]),(662,[tN 0 (m2 2 1 3 2)])],
  .comb 2272 [(1931,[tN 0 m0]),(662,[tN 0 (m2 0 1 2 1)])],
  .comb 2273 [(2231,[tN 0 m0]),(662,[tP 1 (m2 0 1 1 1)])],
  .comb 2274 [(1616,[tN 0 m0]),(662,[tP 1 (m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 1) sub7 = true := by decide +kernel

private def sub8 : List BankStep := [
  .comb 2275 [(1806,[tN 0 m0]),(662,[tN 0 (m1 3 2)])],
  .comb 2276 [(1552,[tN 0 m0]),(662,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2277 [(1934,[tN 0 m0]),(662,[tN 0 (m2 2 1 3 1)])],
  .comb 2278 [(2233,[tN 0 m0]),(662,[tN 0 (m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 1) sub8 = true := by decide +kernel

private def sub9 : List BankStep := [
  .comb 2279 [(1280,[tN 0 m0]),(662,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m3 1 1 2 1 3 3)])],
  .comb 2280 [(2040,[tN 0 m0]),(662,[tP 1 (m2 1 1 3 1)])],
  .comb 2281 [(1907,[tN 0 m0]),(662,[tN 0 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2282 [(1942,[tN 0 m0]),(662,[tN 0 (m2 1 3 2 1),tN 0 (m2 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 1) sub9 = true := by decide +kernel

private def sub10 : List BankStep := [
  .comb 2283 [(2198,[tN 0 m0]),(662,[tP 1 (m2 1 1 2 1)])],
  .comb 2284 [(2201,[tN 0 m0]),(662,[tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2285 [(1016,[tN 0 m0]),(662,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2286 [(1017,[tN 0 m0]),(662,[tP 1 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 1) sub10 = true := by decide +kernel

private def sub11 : List BankStep := [
  .comb 2287 [(1948,[tN 0 m0]),(662,[tN 0 (m1 1 2),tN 0 (m2 1 1 2 1)])],
  .comb 2288 [(1911,[tN 0 m0]),(662,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2289 [(1912,[tN 0 m0]),(662,[tN 0 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2290 [(1913,[tN 0 m0]),(662,[tN 1 (m3 0 2 2 2 3 1),tN 0 (m3 0 2 2 1 3 2),tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 1) sub11 = true := by decide +kernel

private def sub12 : List BankStep := [
  .comb 2291 [(1950,[tN 0 m0]),(662,[tN 1 (m3 0 2 1 2 2 1),tN 0 (m3 0 2 1 1 2 2),tN 0 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2292 [(1418,[tN 0 m0]),(662,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 1 2 2 1 3 2)])],
  .comb 2293 [(1952,[tN 0 m0]),(662,[tP 1 (m1 2 1)])],
  .comb 2294 [(1430,[tN 0 m0]),(662,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 1) sub12 = true := by decide +kernel

private def sub13 : List BankStep := [
  .comb 2295 [(1710,[tN 0 m0]),(662,[tN 0 (m2 0 1 1 1)])],
  .comb 2296 [(2066,[tN 0 m0]),(662,[tN 0 (m2 1 1 3 1)])],
  .comb 2297 [(2105,[tN 0 m0]),(662,[tN 0 (m2 1 1 2 1)])],
  .comb 2298 [(1824,[tN 0 m0]),(662,[tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 1) sub13 = true := by decide +kernel

private def sub14 : List BankStep := [
  .comb 2299 [(1055,[tN 0 m0]),(662,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2300 [(1793,[tN 0 m0]),(662,[tN 0 (m2 2 3 3 2),tN 0 (m2 2 2 3 3)])],
  .comb 2301 [(1924,[tN 0 m0]),(662,[tP 1 (m2 0 2 1 1),tP 1 (m2 0 1 1 2),tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2302 [(666,[tN 0 m0]),(664,[tN 0 m0])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 1) sub14 = true := by decide +kernel

private def sub15 : List BankStep := [
  .comb 2303 [(698,[tN 0 m0]),(664,[tN 0 (m1 3 2)])],
  .comb 2304 [(735,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 1 3 2),tN 0 (m3 0 1 1 1 3 3)])],
  .comb 2305 [(738,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 1 2 3),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2306 [(771,[tN 0 m0]),(664,[tN 0 (m3 1 1 2 1 3 2),tN 0 (m2 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 1) sub15 = true := by decide +kernel

private def sub16 : List BankStep := [
  .comb 2307 [(774,[tN 0 m0]),(664,[tP 1 (m2 1 1 2 3),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2308 [(789,[tN 0 m0]),(664,[tN 0 (m3 0 1 2 1 3 2),tN 0 (m2 0 1 3 3)])],
  .comb 2309 [(792,[tN 0 m0]),(664,[tP 1 (m2 0 1 2 3),tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2310 [(1564,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 1) sub16 = true := by decide +kernel

private def sub17 : List BankStep := [
  .comb 2311 [(855,[tN 0 m0]),(664,[tN 0 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2312 [(1915,[tN 0 m0]),(664,[tP 1 (m2 1 1 2 1)])],
  .comb 2313 [(2293,[tN 0 m0]),(664,[tN 0 (m2 0 1 2 1)])],
  .comb 2314 [(1637,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 1) sub17 = true := by decide +kernel

private def sub18 : List BankStep := [
  .comb 2315 [(1576,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2316 [(1887,[tN 0 m0]),(664,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2317 [(1852,[tN 0 m0]),(664,[tN 0 (m3 1 1 2 2 3 2)])],
  .comb 2318 [(1821,[tN 0 m0]),(664,[tN 0 (m3 0 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 1) sub18 = true := by decide +kernel

private def sub19 : List BankStep := [
  .comb 2319 [(1953,[tN 0 m0]),(664,[tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2320 [(2162,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2321 [(1923,[tN 0 m0]),(664,[tN 0 (m2 1 1 3 1)])],
  .comb 2322 [(2298,[tN 0 m0]),(664,[tP 1 (m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 1) sub19 = true := by decide +kernel

private def sub20 : List BankStep := [
  .comb 2323 [(2256,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2324 [(1894,[tN 0 m0]),(664,[tP 1 (m2 1 2 2 1),tN 0 (m2 1 2 3 1)])],
  .comb 2325 [(1863,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2326 [(1801,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 1) sub20 = true := by decide +kernel

private def sub21 : List BankStep := [
  .comb 2327 [(1830,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2328 [(1927,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2329 [(1803,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2330 [(1831,[tN 0 m0]),(664,[tP 1 (m3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 1) sub21 = true := by decide +kernel

private def sub22 : List BankStep := [
  .comb 2331 [(1928,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2332 [(1866,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2333 [(1832,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2334 [(1929,[tN 0 m0]),(664,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 1) sub22 = true := by decide +kernel

private def sub23 : List BankStep := [
  .comb 2335 [(1834,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2336 [(1933,[tN 0 m0]),(664,[tP 1 (m3 0 2 1 1 3 1)])],
  .comb 2337 [(1870,[tN 0 m0]),(664,[tN 0 (m2 1 2 3 1)])],
  .comb 2338 [(2031,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 1) sub23 = true := by decide +kernel

private def sub24 : List BankStep := [
  .comb 2339 [(1872,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 2 2 1)])],
  .comb 2340 [(1808,[tN 0 m0]),(664,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2341 [(2088,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2342 [(1938,[tN 0 m0]),(664,[tN 0 (m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 1) sub24 = true := by decide +kernel

private def sub25 : List BankStep := [
  .comb 2343 [(1940,[tN 0 m0]),(664,[tP 1 (m2 0 2 2 2)])],
  .comb 2344 [(1941,[tN 0 m0]),(664,[tP 1 (m2 0 2 2 2)])],
  .comb 2345 [(1880,[tN 0 m0]),(664,[tN 0 (m3 1 2 2 2 3 2)])],
  .comb 2346 [(1845,[tN 0 m0]),(664,[tP 1 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 1) sub25 = true := by decide +kernel

private def sub26 : List BankStep := [
  .comb 2347 [(1817,[tN 0 m0]),(664,[tN 0 (m3 0 2 2 2 3 2)])],
  .comb 2348 [(2285,[tN 0 m0]),(664,[tN 0 (m3 0 1 2 2 3 2),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2349 [(2286,[tN 0 m0]),(664,[tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 0 1 2 1 3 1)])],
  .comb 2350 [(1818,[tN 0 m0]),(664,[tN 0 (m3 0 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 1) sub26 = true := by decide +kernel

private def sub27 : List BankStep := [
  .comb 2351 [(1856,[tN 0 m0]),(664,[tN 0 (m2 1 3 3 1)])],
  .comb 2352 [(2299,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 2 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2353 [(1957,[tN 0 m0]),(664,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2354 [(1072,[tN 0 m0]),(664,[tP 1 (m2 1 2 3 2),tP 1 (m3 1 1 2 2 3 1),tP 2 (m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 1) sub27 = true := by decide +kernel

private def sub28 : List BankStep := [
  .comb 2355 [(1082,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 3 3 2),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m3 0 1 1 2 3 3)])],
  .comb 2356 [(1086,[tN 0 m0]),(664,[tP 1 (m3 0 2 1 2 3 2),tP 1 (m4 0 2 1 1 2 1 3 2),tP 1 (m3 0 2 1 1 3 3)])],
  .comb 2357 [(1090,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 3 2 2),tP 1 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2358 [(1094,[tN 0 m0]),(664,[tP 1 (m3 0 2 1 2 2 2),tP 1 (m3 0 2 1 1 2 3),tP 1 (m4 0 2 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 1) sub28 = true := by decide +kernel

private def sub29 : List BankStep := [
  .comb 2359 [(1110,[tN 0 m0]),(664,[tP 1 (m2 1 3 2 2),tP 1 (m2 1 2 2 3),tP 1 (m3 1 2 2 2 3 1)])],
  .comb 2360 [(1665,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 3 2 1),tN 0 (m3 0 1 1 2 2 2),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2361 [(1859,[tN 0 m0]),(664,[tP 1 (m2 1 3 3 1),tP 1 (m3 1 2 2 1 3 1),tP 1 (m2 1 2 3 2)])],
  .comb 2362 [(2220,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 2 3 1),tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 1) sub29 = true := by decide +kernel

private def sub30 : List BankStep := [
  .comb 2363 [(2009,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 2 2 1),tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2364 [(1140,[tN 0 m0]),(664,[tN 0 (m3 0 2 1 1 3 2),tN 0 (m3 0 2 2 1 3 2),tN 0 (m2 0 2 3 3)])],
  .comb 2365 [(1144,[tN 0 m0]),(664,[tP 1 (m3 0 2 1 1 2 2),tP 1 (m2 0 2 2 3),tP 1 (m3 0 2 2 2 3 1)])],
  .comb 2366 [(2114,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 1) sub30 = true := by decide +kernel

private def sub31 : List BankStep := [
  .comb 2367 [(1222,[tN 0 m0]),(664,[tN 0 (m2 1 3 3 2),tN 1 (m3 1 2 2 1 3 2),tN 1 (m2 1 2 3 3)])],
  .comb 2368 [(1961,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2369 [(2180,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 1 2 2)])],
  .comb 2370 [(2022,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 1) sub31 = true := by decide +kernel

private def sub32 : List BankStep := [
  .comb 2371 [(2078,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 1 2 2)])],
  .comb 2372 [(2263,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 2373 [(2264,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 1 2 1)])],
  .comb 2374 [(1611,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 1) sub32 = true := by decide +kernel

private def sub33 : List BankStep := [
  .comb 2375 [(1612,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2376 [(1545,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2377 [(1546,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2378 [(1548,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 1) sub33 = true := by decide +kernel

private def sub34 : List BankStep := [
  .comb 2379 [(1867,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 3 3 2)])],
  .comb 2380 [(1930,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 2 2 1)])],
  .comb 2381 [(1868,[tN 0 m0]),(664,[tN 0 (m2 1 3 3 2)])],
  .comb 2382 [(1833,[tN 0 m0]),(664,[tP 1 (m2 1 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 1) sub34 = true := by decide +kernel

private def sub35 : List BankStep := [
  .comb 2383 [(1805,[tN 0 m0]),(664,[tN 0 (m2 0 3 3 2)])],
  .comb 2384 [(1932,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 1 2 1)])],
  .comb 2385 [(1873,[tN 0 m0]),(664,[tN 0 (m2 1 3 3 1)])],
  .comb 2386 [(1937,[tN 0 m0]),(664,[tP 1 (m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 1) sub35 = true := by decide +kernel

private def sub36 : List BankStep := [
  .comb 2387 [(1905,[tN 0 m0]),(664,[tP 1 (m3 1 2 2 1 3 3),tP 2 (m3 1 1 2 2 3 3),tP 2 (m3 1 1 2 1 3 4)])],
  .comb 2388 [(2279,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 1 3 3),tN 1 (m3 0 1 2 2 3 3),tN 1 (m3 0 1 2 1 3 4)])],
  .comb 2389 [(1623,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2390 [(1559,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 1) sub36 = true := by decide +kernel

private def sub37 : List BankStep := [
  .comb 2391 [(1296,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2392 [(1297,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2393 [(1746,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2394 [(1685,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 1) sub37 = true := by decide +kernel

private def sub38 : List BankStep := [
  .comb 2395 [(1624,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2)])],
  .comb 2396 [(2280,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2397 [(2041,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 1 2 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2398 [(1325,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 1) sub38 = true := by decide +kernel

private def sub39 : List BankStep := [
  .comb 2399 [(1326,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2400 [(2283,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2401 [(2199,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2402 [(1336,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 3 2 1 3 3),tN 1 (m4 0 1 1 2 2 2 3 3),tN 1 (m4 0 1 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 1) sub39 = true := by decide +kernel

private def sub40 : List BankStep := [
  .comb 2403 [(1337,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 2 2 1 3 3),tP 2 (m4 0 2 1 1 2 2 3 3),tP 2 (m4 0 2 1 1 2 1 3 4)])],
  .comb 2404 [(1338,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2405 [(1339,[tN 0 m0]),(664,[tN 0 (m4 0 3 1 2 2 1 3 2),tN 0 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2406 [(1340,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 3 2 3 3 1),tP 2 (m4 0 1 1 2 2 4 3 1),tP 2 (m4 0 1 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 1) sub40 = true := by decide +kernel

private def sub41 : List BankStep := [
  .comb 2407 [(1341,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 1 2 4 3 1),tP 2 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2408 [(1350,[tN 0 m0]),(664,[tN 0 (m3 1 3 2 1 3 3),tN 1 (m3 1 2 2 2 3 3),tN 1 (m3 1 2 2 1 3 4)])],
  .comb 2409 [(1690,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 1 3 3),tP 2 (m4 0 1 1 1 2 2 3 3),tP 2 (m4 0 1 1 1 2 1 3 4)])],
  .comb 2410 [(1691,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 1 (m4 0 1 1 1 2 4 3 1),tN 1 (m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 1) sub41 = true := by decide +kernel

private def sub42 : List BankStep := [
  .comb 2411 [(1561,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 3 2 1 3 2),tN 1 (m4 0 1 1 2 2 2 3 2),tN 1 (m4 0 1 1 2 2 1 3 3)])],
  .comb 2412 [(2284,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2),tP 2 (m4 0 1 1 1 2 1 3 3)])],
  .comb 2413 [(1356,[tN 0 m0]),(664,[tP 1 (m3 1 4 2 1 3 2),tP 1 (m3 1 3 2 2 3 2)])],
  .comb 2414 [(1754,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 2 2 1 3 3),tN 1 (m4 0 1 1 1 2 2 3 3),tN 1 (m4 0 1 1 1 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 1) sub42 = true := by decide +kernel

private def sub43 : List BankStep := [
  .comb 2415 [(1755,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 2 2 1 3 2),tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2416 [(1756,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 1 2 4 3 1),tP 2 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2417 [(1563,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 4 2 1 3 1),tP 1 (m4 0 1 1 3 2 2 3 1)])],
  .comb 2418 [(1370,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 1 2 1 3 3),tP 2 (m3 0 2 2 2 3 3),tP 2 (m3 0 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 1) sub43 = true := by decide +kernel

private def sub44 : List BankStep := [
  .comb 2419 [(1565,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 2 2 1 3 2),tN 1 (m4 0 2 1 1 2 2 3 2),tN 1 (m4 0 2 1 1 2 1 3 3)])],
  .comb 2420 [(2098,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2),tP 2 (m4 0 1 1 1 2 1 3 3)])],
  .comb 2421 [(1374,[tN 0 m0]),(664,[tN 0 (m4 0 3 1 1 2 1 3 2),tN 0 (m3 0 3 2 2 3 2)])],
  .comb 2422 [(1567,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 2 2 1 3 1),tP 1 (m4 0 3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 1) sub44 = true := by decide +kernel

private def sub45 : List BankStep := [
  .comb 2423 [(1396,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 3 2 3 3 1),tP 1 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2424 [(1397,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2425 [(1633,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 3 2 2 3 1),tP 1 (m4 0 1 1 3 2 1 3 2)])],
  .comb 2426 [(1765,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 1) sub45 = true := by decide +kernel

private def sub46 : List BankStep := [
  .comb 2427 [(1635,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 3 1 1 2 1 3 2)])],
  .comb 2428 [(1885,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 3 3 1),tN 0 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2429 [(1820,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 2 3 1),tP 1 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2430 [(1849,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 3 2 2),tP 1 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 1) sub46 = true := by decide +kernel

private def sub47 : List BankStep := [
  .comb 2431 [(1951,[tN 0 m0]),(664,[tN 0 (m3 0 3 1 1 2 2),tN 0 (m4 0 3 1 1 2 1 3 1)])],
  .comb 2432 [(1446,[tN 0 m0]),(664,[tN 0 (m3 0 3 1 2 3 2),tN 0 (m3 0 2 1 3 3 2),tN 0 (m4 0 2 1 2 2 1 3 2),tN 0 (m3 0 2 1 2 3 3)])],
  .comb 2433 [(1451,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 2 2 2),tP 1 (m3 0 2 1 3 2 2),tP 1 (m3 0 2 1 2 2 3),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2434 [(1456,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 2 1 2 2 3 3 1),tP 1 (m4 0 2 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 1) sub47 = true := by decide +kernel

private def sub48 : List BankStep := [
  .comb 2435 [(1461,[tN 0 m0]),(664,[tN 0 (m4 0 3 1 2 2 1 3 3),tN 0 (m4 0 2 1 3 2 1 3 3),tN 1 (m4 0 2 1 2 2 2 3 3),tN 1 (m4 0 2 1 2 2 1 3 4)])],
  .comb 2436 [(1768,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 2 2 1 3 3),tN 0 (m4 0 1 1 3 2 1 3 3),tN 1 (m4 0 1 1 2 2 2 3 3),tN 1 (m4 0 1 1 2 2 1 3 4)])],
  .comb 2437 [(1701,[tN 0 m0]),(664,[tN 0 (m4 0 3 1 1 2 1 3 3),tN 0 (m4 0 2 1 2 2 1 3 3),tN 1 (m4 0 2 1 1 2 2 3 3),tN 1 (m4 0 2 1 1 2 1 3 4)])],
  .comb 2438 [(1464,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 2 2 3 3 1),tP 1 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 2 1 2 2 4 3 1),tP 2 (m4 0 2 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 1) sub48 = true := by decide +kernel

private def sub49 : List BankStep := [
  .comb 2439 [(1702,[tN 0 m0]),(664,[tN 0 (m4 0 3 1 1 2 3 3 1),tN 0 (m4 0 2 1 2 2 3 3 1),tN 1 (m4 0 2 1 1 2 4 3 1),tN 1 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2440 [(1468,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 4 2 1 3 2),tP 1 (m4 0 2 1 3 2 2 3 2)])],
  .comb 2441 [(1770,[tN 0 m0]),(664,[tN 0 (m4 0 1 1 4 2 1 3 2),tN 0 (m4 0 1 1 3 2 2 3 2)])],
  .comb 2442 [(1479,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 3 2 1 3 2),tP 1 (m4 0 3 1 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 1) sub49 = true := by decide +kernel

private def sub50 : List BankStep := [
  .comb 2443 [(1481,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 3 2 3 3 1),tN 0 (m4 0 2 1 3 2 2 3 2)])],
  .comb 2444 [(1483,[tN 0 m0]),(664,[tN 0 (m4 0 3 1 2 2 3 3 1),tN 0 (m4 0 3 1 2 2 2 3 2)])],
  .comb 2445 [(1707,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 2 2 1 3 2),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2446 [(1954,[tN 0 m0]),(664,[tP 2 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 1) sub50 = true := by decide +kernel

private def sub51 : List BankStep := [
  .comb 2447 [(1890,[tN 0 m0]),(664,[tP 2 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2448 [(2254,[tN 0 m0]),(664,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2449 [(2161,[tN 0 m0]),(664,[tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2450 [(2164,[tN 0 m0]),(664,[tP 1 (m3 0 2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 1) sub51 = true := by decide +kernel

private def sub52 : List BankStep := [
  .comb 2451 [(2255,[tN 0 m0]),(664,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2452 [(1653,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 1 3 2),tP 1 (m4 0 2 1 2 2 1 3 1),tP 2 (m3 0 2 1 2 3 2)])],
  .comb 2453 [(1654,[tN 0 m0]),(664,[tN 0 (m3 0 2 1 3 3 1),tN 0 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2454 [(1655,[tN 0 m0]),(664,[tN 0 (m3 0 3 1 3 3 1),tN 0 (m4 0 3 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 1) sub52 = true := by decide +kernel

private def sub53 : List BankStep := [
  .comb 2455 [(1589,[tN 0 m0]),(664,[tN 0 (m3 0 2 1 3 2 2),tN 0 (m4 0 2 1 3 2 1 3 1)])],
  .comb 2456 [(1590,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 2 2 2),tP 1 (m4 0 3 1 2 2 1 3 1)])],
  .comb 2457 [(1591,[tN 0 m0]),(664,[tP 1 (m3 0 3 1 2 2 1),tP 1 (m3 0 2 1 3 2 1),tP 1 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2458 [(1517,[tN 0 m0]),(664,[tP 2 (m4 0 2 1 3 2 1 3 3),tP 2 (m4 0 2 1 2 2 2 3 3),tP 2 (m4 0 2 1 2 2 1 3 4)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 1) sub53 = true := by decide +kernel

private def sub54 : List BankStep := [
  .comb 2459 [(1518,[tN 0 m0]),(664,[tP 2 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 2 1 2 2 4 3 1),tP 2 (m4 0 2 1 2 2 3 3 2)])],
  .comb 2460 [(1521,[tN 0 m0]),(664,[tP 1 (m4 0 3 1 3 2 1 3 3),tP 2 (m4 0 2 1 4 2 1 3 3),tP 2 (m4 0 2 1 3 2 2 3 3),tP 2 (m4 0 2 1 3 2 1 3 4)])],
  .comb 2461 [(1788,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 3 2 1 3 3),tP 2 (m4 0 1 1 4 2 1 3 3),tP 2 (m4 0 1 1 3 2 2 3 3),tP 2 (m4 0 1 1 3 2 1 3 4)])],
  .comb 2462 [(1789,[tN 0 m0]),(664,[tP 1 (m4 0 2 1 3 2 3 3 1),tP 2 (m4 0 1 1 4 2 3 3 1),tP 2 (m4 0 1 1 3 2 4 3 1),tP 2 (m4 0 1 1 3 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 1) sub54 = true := by decide +kernel

private def sub55 : List BankStep := [
  .comb 2463 [(1526,[tN 0 m0]),(664,[tN 0 (m4 0 4 1 3 2 1 3 2),tN 0 (m4 0 3 1 4 2 1 3 2),tN 0 (m4 0 3 1 3 2 2 3 2)])],
  .comb 2464 [(1596,[tN 0 m0]),(664,[tN 0 (m4 0 4 1 3 2 1 3 1),tN 0 (m4 0 3 1 4 2 1 3 1),tN 0 (m4 0 3 1 3 2 2 3 1)])],
  .comb 2465 [(1719,[tN 0 m0]),(664,[tP 1 (m4 0 4 1 1 2 1 3 3),tP 2 (m4 0 3 1 2 2 1 3 3),tP 2 (m4 0 3 1 1 2 2 3 3),tP 2 (m4 0 3 1 1 2 1 3 4)])],
  .comb 2466 [(1720,[tN 0 m0]),(664,[tN 0 (m4 0 4 1 1 2 3 3 1),tN 1 (m4 0 3 1 2 2 3 3 1),tN 1 (m4 0 3 1 1 2 4 3 1),tN 1 (m4 0 3 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 1) sub55 = true := by decide +kernel

private def sub56 : List BankStep := [
  .comb 2467 [(1659,[tN 0 m0]),(664,[tN 0 (m4 0 4 1 2 2 2 3 1),tN 0 (m4 0 3 1 3 2 2 3 1),tN 0 (m4 0 3 1 3 2 1 3 2)])],
  .comb 2468 [(1790,[tN 0 m0]),(664,[tP 4 (m4 0 1 1 1 2 1 3 3),tP 4 (m3 0 1 1 1 3 4)])],
  .comb 2469 [(1792,[tN 0 m0]),(664,[tP 1 (m3 0 1 1 4 2 1),tP 1 (m3 0 1 1 3 2 2)])],
  .comb 2470 [(1893,[tN 0 m0]),(664,[tN 0 (m3 0 2 1 2 3 2),tN 1 (m3 0 1 1 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 1) sub56 = true := by decide +kernel

private def sub57 : List BankStep := [
  .comb 2471 [(2259,[tN 0 m0]),(664,[tN 0 (m2 0 4 1 2)])],
  .comb 2472 [(676,[tP 1 m0]),(674,[tN 0 m0])],
  .comb 2473 [(700,[tP 1 m0]),(674,[tP 1 (m2 1 1 3 1)])],
  .comb 2474 [(714,[tP 1 m0]),(674,[tN 0 (m2 1 1 2 2),tP 2 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 1) sub57 = true := by decide +kernel

private def sub58 : List BankStep := [
  .comb 2475 [(719,[tP 1 m0]),(674,[tP 2 (m2 1 1 2 2),tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2476 [(728,[tP 1 m0]),(674,[tN 1 (m3 1 1 2 1 3 1),tN 0 (m2 1 1 3 2)])],
  .comb 2477 [(730,[tP 1 m0]),(674,[tN 1 (m2 1 1 2 2),tP 1 (m3 1 1 2 1 3 1),tP 1 (m2 1 1 3 2)])],
  .comb 2478 [(741,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 2 3 1),tP 1 (m3 0 1 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 1) sub58 = true := by decide +kernel

private def sub59 : List BankStep := [
  .comb 2479 [(744,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 2 3),tP 1 (m4 0 1 1 1 2 2 3 1)])],
  .comb 2480 [(777,[tP 1 m0]),(674,[tP 1 (m2 1 1 2 3),tP 1 (m3 1 1 2 2 3 1)])],
  .comb 2481 [(804,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2482 [(807,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 1) sub59 = true := by decide +kernel

private def sub60 : List BankStep := [
  .comb 2483 [(1569,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 2484 [(2143,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 2 1),tN 0 (m2 0 1 2 2)])],
  .comb 2485 [(2052,[tP 1 m0]),(674,[tN 0 (m2 0 1 2 2),tN 0 (m3 0 1 2 1 3 1)])],
  .comb 2486 [(853,[tP 1 m0]),(674,[tN 0 (m3 0 2 1 2 3 1),tP 1 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 1) sub60 = true := by decide +kernel

private def sub61 : List BankStep := [
  .comb 2487 [(2311,[tP 1 m0]),(674,[tP 1 (m3 1 1 2 2 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2488 [(2156,[tP 1 m0]),(674,[tP 1 (m2 0 1 1 1)])],
  .comb 2489 [(2157,[tP 1 m0]),(674,[tP 1 (m2 0 2 1 1)])],
  .comb 2490 [(1704,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 1) sub61 = true := by decide +kernel

private def sub62 : List BankStep := [
  .comb 2491 [(1577,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2492 [(1916,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2493 [(1918,[tP 1 m0]),(674,[tP 1 (m3 1 1 2 1 3 1)])],
  .comb 2494 [(1853,[tP 1 m0]),(674,[tN 0 (m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 1) sub62 = true := by decide +kernel

private def sub63 : List BankStep := [
  .comb 2495 [(2321,[tP 1 m0]),(674,[tP 1 (m2 2 2 3 2)])],
  .comb 2496 [(2001,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2497 [(2166,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2498 [(2167,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 1) sub63 = true := by decide +kernel

private def sub64 : List BankStep := [
  .comb 2499 [(2067,[tP 1 m0]),(674,[tN 0 (m3 0 1 2 1 3 2)])],
  .comb 2500 [(2212,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 2 2 2)])],
  .comb 2501 [(2068,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 2 2),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2502 [(2069,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 1 2 3 1),tN 0 (m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 1) sub64 = true := by decide +kernel

private def sub65 : List BankStep := [
  .comb 2503 [(2324,[tP 1 m0]),(674,[tN 1 (m2 1 2 2 1),tP 2 (m2 1 2 3 1),tN 0 (m2 1 1 2 2),tP 1 (m2 1 1 3 2)])],
  .comb 2504 [(2070,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 3 1),tN 0 (m3 0 1 2 1 3 1),tP 1 (m2 1 2 3 1),tP 1 (m3 1 1 2 1 3 1),tN 1 (m2 2 2 3 1)])],
  .comb 2505 [(2172,[tP 1 m0]),(674,[tN 0 (m2 0 3 2 1),tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2506 [(2174,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 1) sub65 = true := by decide +kernel

private def sub66 : List BankStep := [
  .comb 2507 [(2072,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 2 2),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2508 [(2073,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2509 [(2074,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2510 [(2075,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 1) sub66 = true := by decide +kernel

private def sub67 : List BankStep := [
  .comb 2511 [(940,[tP 1 m0]),(674,[tP 1 (m3 1 1 2 2 3 1),tP 1 (m3 1 1 2 1 3 2)])],
  .comb 2512 [(942,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m3 0 2 1 2 3 1),tP 2 (m3 0 2 2 2 3 1)])],
  .comb 2513 [(1898,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 2)])],
  .comb 2514 [(1962,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 1) sub67 = true := by decide +kernel

private def sub68 : List BankStep := [
  .comb 2515 [(2327,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2516 [(2120,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2517 [(1899,[tP 1 m0]),(674,[tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2518 [(1964,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 1) sub68 = true := by decide +kernel

private def sub69 : List BankStep := [
  .comb 2519 [(2330,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 1 3 1)])],
  .comb 2520 [(2121,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2521 [(2333,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2522 [(2122,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 1) sub69 = true := by decide +kernel

private def sub70 : List BankStep := [
  .comb 2523 [(1900,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 3 2)])],
  .comb 2524 [(1902,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2525 [(2335,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 2 3 1)])],
  .comb 2526 [(2124,[tP 1 m0]),(674,[tP 1 (m3 0 2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 1) sub70 = true := by decide +kernel

private def sub71 : List BankStep := [
  .comb 2527 [(2337,[tP 1 m0]),(674,[tP 1 (m2 1 2 3 1)])],
  .comb 2528 [(2126,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 3 1)])],
  .comb 2529 [(1972,[tP 1 m0]),(674,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2530 [(2131,[tP 1 m0]),(674,[tP 1 (m2 0 2 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 1) sub71 = true := by decide +kernel

private def sub72 : List BankStep := [
  .comb 2531 [(1875,[tP 1 m0]),(674,[tP 1 (m3 1 2 2 1 3 1),tN 0 (m3 1 1 2 1 3 2)])],
  .comb 2532 [(2042,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 2 3 1),tN 0 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2533 [(2044,[tP 1 m0]),(674,[tN 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2534 [(2136,[tP 1 m0]),(674,[tN 0 (m2 0 2 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 1) sub72 = true := by decide +kernel

private def sub73 : List BankStep := [
  .comb 2535 [(2137,[tP 1 m0]),(674,[tN 0 (m2 0 2 1 2)])],
  .comb 2536 [(1881,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 1 3 2),tN 0 (m3 1 1 2 1 3 1)])],
  .comb 2537 [(1844,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 2 3 1)])],
  .comb 2538 [(1981,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 1) sub73 = true := by decide +kernel

private def sub74 : List BankStep := [
  .comb 2539 [(2047,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 1 3 1),tP 1 (m3 0 1 1 1 3 1)])],
  .comb 2540 [(2142,[tP 1 m0]),(674,[tN 0 (m3 0 2 1 2 2 1)])],
  .comb 2541 [(2144,[tP 1 m0]),(674,[tN 0 (m3 0 2 1 1 3 1),tN 0 (m3 0 1 1 2 3 1)])],
  .comb 2542 [(2050,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 1) sub74 = true := by decide +kernel

private def sub75 : List BankStep := [
  .comb 2543 [(2148,[tP 1 m0]),(674,[tP 1 (m3 0 2 1 1 2 1)])],
  .comb 2544 [(2054,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2545 [(2055,[tP 1 m0]),(674,[tN 0 (m2 0 2 2 2)])],
  .comb 2546 [(1886,[tP 1 m0]),(674,[tP 1 (m3 1 1 2 2 3 1),tP 2 (m3 1 1 2 1 3 2),tN 0 (m2 2 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 1) sub75 = true := by decide +kernel

private def sub76 : List BankStep := [
  .comb 2547 [(1851,[tP 1 m0]),(674,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2548 [(2061,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 1),tP 2 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2549 [(2062,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 1 3 1),tP 1 (m3 0 1 1 2 2 2),tN 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2550 [(2063,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 1 3 1),tP 2 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 1) sub76 = true := by decide +kernel

private def sub77 : List BankStep := [
  .comb 2551 [(1997,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2552 [(1998,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 1)])],
  .comb 2553 [(2160,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 1),tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2554 [(2163,[tP 1 m0]),(674,[tP 1 (m2 0 3 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 1) sub77 = true := by decide +kernel

private def sub78 : List BankStep := [
  .comb 2555 [(1858,[tP 1 m0]),(674,[tN 0 (m3 1 1 2 2 3 1)])],
  .comb 2556 [(2006,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 1 3 1)])],
  .comb 2557 [(1074,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 1 3 1),tN 1 (m4 0 1 1 2 2 1 3 1),tN 0 (m3 0 1 1 2 3 2)])],
  .comb 2558 [(1078,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 2 3 2),tN 0 (m3 0 1 2 3 3 2),tN 0 (m3 0 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 1) sub78 = true := by decide +kernel

private def sub79 : List BankStep := [
  .comb 2559 [(2357,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 3 2 2),tN 0 (m3 0 1 1 2 2 3),tN 0 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2560 [(1102,[tP 1 m0]),(674,[tN 0 (m3 1 1 2 2 3 2),tN 0 (m2 2 3 3 2),tN 0 (m2 2 2 3 3)])],
  .comb 2561 [(1664,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 2),tP 1 (m3 0 1 2 2 3 2),tP 1 (m3 0 1 2 1 3 3)])],
  .comb 2562 [(2359,[tP 1 m0]),(674,[tN 0 (m2 1 3 2 2),tN 0 (m2 1 2 2 3),tN 0 (m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 1) sub79 = true := by decide +kernel

private def sub80 : List BankStep := [
  .comb 2563 [(1796,[tP 1 m0]),(674,[tP 1 (m3 0 2 1 1 2 3),tP 1 (m3 0 1 1 2 2 3),tP 1 (m4 0 1 1 2 2 2 3 1)])],
  .comb 2564 [(2360,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 3 2 1),tP 1 (m3 0 1 1 2 2 2),tP 1 (m4 0 1 1 2 2 1 3 1)])],
  .comb 2565 [(2260,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1),tP 1 (m3 0 1 2 2 3 1),tP 1 (m3 0 1 2 1 3 2)])],
  .comb 2566 [(2363,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 2 2 1),tP 1 (m3 0 1 1 1 2 2),tP 1 (m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 1) sub80 = true := by decide +kernel

private def sub81 : List BankStep := [
  .comb 2567 [(1167,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 1 3 1),tN 0 (m4 0 2 1 1 2 1 3 1),tN 0 (m3 0 2 2 2 3 1)])],
  .comb 2568 [(1170,[tP 1 m0]),(674,[tP 1 (m3 0 3 1 1 2 2),tP 1 (m3 0 2 1 2 2 2),tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2569 [(2076,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 1 3 1),tN 0 (m4 0 1 1 1 2 1 3 1),tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2570 [(1605,[tP 1 m0]),(674,[tN 0 (m2 0 3 2 2),tN 0 (m3 0 2 1 1 2 2),tN 0 (m2 0 2 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 1) sub81 = true := by decide +kernel

private def sub82 : List BankStep := [
  .comb 2571 [(2116,[tP 1 m0]),(674,[tN 0 (m2 0 2 2 2),tN 0 (m3 0 1 1 1 2 2),tN 0 (m2 0 1 2 3)])],
  .comb 2572 [(2019,[tP 1 m0]),(674,[tP 1 (m2 0 3 2 2),tP 1 (m3 0 2 1 1 2 2),tP 1 (m4 0 2 1 1 2 1 3 1)])],
  .comb 2573 [(2368,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 3 2)])],
  .comb 2574 [(2224,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 1) sub82 = true := by decide +kernel

private def sub83 : List BankStep := [
  .comb 2575 [(2370,[tP 1 m0]),(674,[tN 0 (m3 0 1 2 2 3 1)])],
  .comb 2576 [(2372,[tP 1 m0]),(674,[tP 1 (m3 0 1 2 2 3 1)])],
  .comb 2577 [(2079,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 2578 [(2024,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 1) sub83 = true := by decide +kernel

private def sub84 : List BankStep := [
  .comb 2579 [(2025,[tP 1 m0]),(674,[tN 0 (m3 0 1 1 2 2 1)])],
  .comb 2580 [(2376,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2581 [(2378,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 1 3 1)])],
  .comb 2582 [(1672,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 1) sub84 = true := by decide +kernel

private def sub85 : List BankStep := [
  .comb 2583 [(1673,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2584 [(1549,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2585 [(1965,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 1 3 2)])],
  .comb 2586 [(1901,[tP 1 m0]),(674,[tN 0 (m2 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 1) sub85 = true := by decide +kernel

private def sub86 : List BankStep := [
  .comb 2587 [(1966,[tP 1 m0]),(674,[tP 1 (m3 0 2 2 1 3 2)])],
  .comb 2588 [(2382,[tP 1 m0]),(674,[tN 0 (m2 1 3 2 1)])],
  .comb 2589 [(1903,[tP 1 m0]),(674,[tN 0 (m1 3 3)])],
  .comb 2590 [(1904,[tP 1 m0]),(674,[tP 1 (m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 1) sub86 = true := by decide +kernel

private def sub87 : List BankStep := [
  .comb 2591 [(1968,[tP 1 m0]),(674,[tN 0 (m2 0 3 3 2)])],
  .comb 2592 [(2127,[tP 1 m0]),(674,[tP 1 (m2 0 3 1 1)])],
  .comb 2593 [(1970,[tP 1 m0]),(674,[tP 1 (m3 0 3 2 1 3 1)])],
  .comb 2594 [(2130,[tP 1 m0]),(674,[tN 0 (m2 0 3 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 1) sub87 = true := by decide +kernel

private def sub88 : List BankStep := [
  .comb 2595 [(1839,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 3 3 1),tN 0 (m3 1 1 2 4 3 1)])],
  .comb 2596 [(2039,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 1 3 2),tP 2 (m4 0 1 1 2 2 1 3 2),tP 2 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2597 [(1874,[tP 1 m0]),(674,[tP 1 (m3 1 2 2 2 3 2),tP 1 (m3 1 2 2 1 3 3),tP 1 (m3 1 1 2 3 3 2),tP 2 (m3 1 1 2 2 3 3)])],
  .comb 2598 [(1684,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 1) sub88 = true := by decide +kernel

private def sub89 : List BankStep := [
  .comb 2599 [(2390,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 2 2 1 3 1)])],
  .comb 2600 [(1295,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 1 2 4 3 1)])],
  .comb 2601 [(2392,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 4 3 1),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2602 [(1299,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 1) sub89 = true := by decide +kernel

private def sub90 : List BankStep := [
  .comb 2603 [(1302,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 3 3 1),tN 0 (m3 1 1 2 4 3 1)])],
  .comb 2604 [(1747,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 3 3 1),tP 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2605 [(2394,[tP 1 m0]),(674,[tP 1 (m3 0 1 2 4 3 1),tP 1 (m3 0 1 2 3 3 2)])],
  .comb 2606 [(1687,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 3 3 1),tN 0 (m3 0 2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 1) sub90 = true := by decide +kernel

private def sub91 : List BankStep := [
  .comb 2607 [(2395,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 1 2 3 3 1),tN 0 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2608 [(2396,[tP 1 m0]),(674,[tP 1 (m3 0 1 2 3 3 1),tP 1 (m3 0 1 2 2 3 2)])],
  .comb 2609 [(2281,[tP 1 m0]),(674,[tN 0 (m3 0 1 2 3 3 1),tN 0 (m3 0 1 2 2 3 2)])],
  .comb 2610 [(2241,[tP 1 m0]),(674,[tP 1 (m3 0 1 1 2 2 2),tP 1 (m3 0 1 1 1 2 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 1) sub91 = true := by decide +kernel

private def sub92 : List BankStep := [
  .comb 2611 [(1327,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2612 [(2244,[tP 1 m0]),(674,[tP 1 (m3 0 2 1 1 2 2),tP 1 (m3 0 1 1 2 2 2)])],
  .comb 2613 [(1335,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 1 2 4 3 2)])],
  .comb 2614 [(2406,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 1) sub92 = true := by decide +kernel

private def sub93 : List BankStep := [
  .comb 2615 [(1343,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 2 3 2),tP 2 (m4 0 2 1 2 2 2 3 2),tP 2 (m4 0 2 1 1 2 3 3 2)])],
  .comb 2616 [(1344,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 2 3 1),tP 1 (m4 0 3 1 2 2 2 3 1)])],
  .comb 2617 [(1345,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 2 (m4 0 2 1 2 2 3 3 1),tP 2 (m4 0 2 1 2 2 2 3 2)])],
  .comb 2618 [(1352,[tP 1 m0]),(674,[tN 0 (m3 1 2 2 3 3 2),tN 0 (m3 1 1 2 4 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 1) sub93 = true := by decide +kernel

private def sub94 : List BankStep := [
  .comb 2619 [(2410,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 1 2 4 3 1),tP 1 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2620 [(1626,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 2 3 2),tN 0 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2621 [(1757,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 2 3 1),tP 1 (m4 0 2 1 2 2 2 3 1)])],
  .comb 2622 [(1758,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 2 3 2),tP 2 (m4 0 1 1 2 2 2 3 2),tP 2 (m4 0 1 1 1 2 3 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 1) sub94 = true := by decide +kernel

private def sub95 : List BankStep := [
  .comb 2623 [(1759,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 2 (m4 0 1 1 2 2 3 3 1),tP 2 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2624 [(1562,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 1 2 4 3 1)])],
  .comb 2625 [(2245,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 2 3 1),tN 0 (m4 0 1 1 1 2 3 3 1)])],
  .comb 2626 [(1693,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 3 3 1),tN 1 (m4 0 2 1 1 2 3 3 1),tN 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 1) sub95 = true := by decide +kernel

private def sub96 : List BankStep := [
  .comb 2627 [(2288,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 3 3 1),tN 1 (m4 0 1 1 1 2 3 3 1),tN 1 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2628 [(1382,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 1 3 2),tP 2 (m4 0 2 1 2 2 1 3 2),tP 2 (m4 0 2 1 1 2 2 3 2)])],
  .comb 2629 [(1384,[tP 1 m0]),(674,[tP 1 (m4 0 4 1 1 2 1 3 1),tP 1 (m4 0 3 1 2 2 1 3 1)])],
  .comb 2630 [(1571,[tP 1 m0]),(674,[tN 0 (m3 0 4 1 1 2 2),tN 0 (m3 0 3 1 2 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 1) sub96 = true := by decide +kernel

private def sub97 : List BankStep := [
  .comb 2631 [(1395,[tP 1 m0]),(674,[tN 0 (m4 0 1 1 2 2 3 3 2),tN 0 (m4 0 1 1 2 2 2 3 3),tN 0 (m4 0 1 1 1 2 4 3 2),tN 1 (m4 0 1 1 1 2 3 3 3)])],
  .comb 2632 [(2423,[tP 1 m0]),(674,[tN 1 (m4 0 1 1 3 2 3 3 1),tN 0 (m4 0 1 1 3 2 2 3 2),tN 0 (m4 0 1 1 2 2 4 3 1),tN 0 (m4 0 1 1 2 2 3 3 2)])],
  .comb 2633 [(1399,[tP 1 m0]),(674,[tP 1 (m4 0 3 1 1 2 3 3 1),tP 1 (m4 0 3 1 1 2 2 3 2)])],
  .comb 2634 [(1632,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 2 2 1 3 3),tP 1 (m4 0 1 1 1 2 3 3 2),tP 2 (m4 0 1 1 1 2 2 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 1) sub97 = true := by decide +kernel

private def sub98 : List BankStep := [
  .comb 2635 [(1574,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 3 3 1),tP 1 (m4 0 1 1 2 2 2 3 2),tP 1 (m4 0 1 1 1 2 4 3 1),tP 2 (m4 0 1 1 1 2 3 3 2)])],
  .comb 2636 [(2425,[tP 1 m0]),(674,[tN 1 (m4 0 1 1 3 2 2 3 1),tN 0 (m4 0 1 1 3 2 1 3 2),tN 0 (m4 0 1 1 2 2 3 3 1),tN 0 (m4 0 1 1 2 2 2 3 2)])],
  .comb 2637 [(2249,[tP 1 m0]),(674,[tP 1 (m4 0 1 1 2 2 2 3 1),tP 1 (m4 0 1 1 2 2 1 3 2),tP 1 (m4 0 1 1 1 2 3 3 1),tP 2 (m4 0 1 1 1 2 2 3 2)])],
  .comb 2638 [(1766,[tP 1 m0]),(674,[tP 1 (m4 0 2 1 1 2 3 3 1),tP 1 (m4 0 2 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 1) sub98 = true := by decide +kernel

private def sub99 : List BankStep := [
  .comb 2639 [(1698,[tP 1 m0]),(674,[tN 0 (m3 0 3 2 3 3 1),tN 0 (m3 0 3 2 2 3 2)])],
  .comb 2640 [(2290,[tP 1 m0]),(674,[tN 0 (m3 0 2 2 3 3 1),tN 0 (m3 0 2 2 2 3 2)])],
  .comb 2641 [(1994,[tP 1 m0]),(674,[tN 0 (m4 0 2 1 1 2 1 3 2),tN 1 (m3 0 2 2 2 3 2)])],
  .comb 2642 [(2430,[tP 1 m0]),(674,[tN 1 (m3 0 1 1 3 2 2),tN 0 (m4 0 1 1 3 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 1) sub99 = true := by decide +kernel

def stepChunk4 : List BankStep := sub0 ++ sub1 ++ sub2 ++ sub3 ++ sub4 ++ sub5 ++ sub6 ++ sub7 ++ sub8 ++ sub9 ++ sub10 ++ sub11 ++ sub12 ++ sub13 ++ sub14 ++ sub15 ++ sub16 ++ sub17 ++ sub18 ++ sub19 ++ sub20 ++ sub21 ++ sub22 ++ sub23 ++ sub24 ++ sub25 ++ sub26 ++ sub27 ++ sub28 ++ sub29 ++ sub30 ++ sub31 ++ sub32 ++ sub33 ++ sub34 ++ sub35 ++ sub36 ++ sub37 ++ sub38 ++ sub39 ++ sub40 ++ sub41 ++ sub42 ++ sub43 ++ sub44 ++ sub45 ++ sub46 ++ sub47 ++ sub48 ++ sub49 ++ sub50 ++ sub51 ++ sub52 ++ sub53 ++ sub54 ++ sub55 ++ sub56 ++ sub57 ++ sub58 ++ sub59 ++ sub60 ++ sub61 ++ sub62 ++ sub63 ++ sub64 ++ sub65 ++ sub66 ++ sub67 ++ sub68 ++ sub69 ++ sub70 ++ sub71 ++ sub72 ++ sub73 ++ sub74 ++ sub75 ++ sub76 ++ sub77 ++ sub78 ++ sub79 ++ sub80 ++ sub81 ++ sub82 ++ sub83 ++ sub84 ++ sub85 ++ sub86 ++ sub87 ++ sub88 ++ sub89 ++ sub90 ++ sub91 ++ sub92 ++ sub93 ++ sub94 ++ sub95 ++ sub96 ++ sub97 ++ sub98 ++ sub99

theorem step4_ok : checkStepChunk bank (deg3Guards 1) stepChunk4 = true := by
  unfold stepChunk4 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart1
