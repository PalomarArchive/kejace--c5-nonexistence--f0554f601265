module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0.Bank

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0

open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3

set_option maxRecDepth 262144
set_option maxHeartbeats 16000000

abbrev _p_Chart0_Step3_m0 : List (Nat × Nat) := []
abbrev _p_Chart0_Step3_m1 (a b : Nat) : List (Nat × Nat) := [(a, b)]
abbrev _p_Chart0_Step3_m2 (a b c d : Nat) : List (Nat × Nat) := [(a, b), (c, d)]
abbrev _p_Chart0_Step3_m3 (a b c d e f : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f)]
abbrev _p_Chart0_Step3_m4 (a b c d e f g h : Nat) : List (Nat × Nat) := [(a, b), (c, d), (e, f), (g, h)]
abbrev _p_Chart0_Step3_tP (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.ofNat c, m)
abbrev _p_Chart0_Step3_tN (c : Nat) (m : List (Nat × Nat)) : Int × List (Nat × Nat) := (Int.negSucc c, m)

def _p_Chart0_Step3_sub0 : List BankStep := [
  .comb 1804 [(913,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1805 [(1481,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 2)])],
  .comb 1806 [(924,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1807 [(1612,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub0_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub0 = true := by decide +kernel

def _p_Chart0_Step3_sub1 : List BankStep := [
  .comb 1808 [(315,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 3 2)])],
  .comb 1809 [(321,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 3 2)])],
  .comb 1810 [(1202,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 3 2)])],
  .comb 1811 [(1780,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub1_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub1 = true := by decide +kernel

def _p_Chart0_Step3_sub2 : List BankStep := [
  .comb 1812 [(952,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 1813 [(1491,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 1814 [(1781,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1815 [(1782,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub2_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub2 = true := by decide +kernel

def _p_Chart0_Step3_sub3 : List BankStep := [
  .comb 1816 [(1222,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])],
  .comb 1817 [(967,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 1)])],
  .comb 1818 [(1250,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 2)])],
  .comb 1819 [(1756,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub3_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub3 = true := by decide +kernel

def _p_Chart0_Step3_sub4 : List BankStep := [
  .comb 1820 [(1786,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 1821 [(1787,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 2 1)])],
  .comb 1822 [(1567,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 1823 [(1510,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 3 1 1 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub4_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub4 = true := by decide +kernel

def _p_Chart0_Step3_sub5 : List BankStep := [
  .comb 1824 [(1357,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1825 [(836,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 1826 [(838,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 3 1)])],
  .comb 1827 [(1718,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub5_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub5 = true := by decide +kernel

def _p_Chart0_Step3_sub6 : List BankStep := [
  .comb 1828 [(1766,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 1829 [(1723,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 1830 [(858,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 3 1)])],
  .comb 1831 [(1737,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub6_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub6 = true := by decide +kernel

def _p_Chart0_Step3_sub7 : List BankStep := [
  .comb 1832 [(1801,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1833 [(1670,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 1834 [(1544,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(615,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 2)])],
  .comb 1835 [(1546,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub7_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub7 = true := by decide +kernel

def _p_Chart0_Step3_sub8 : List BankStep := [
  .comb 1836 [(1479,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 1837 [(1480,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1838 [(911,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1839 [(923,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub8_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub8 = true := by decide +kernel

def _p_Chart0_Step3_sub9 : List BankStep := [
  .comb 1840 [(1553,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 1841 [(1195,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 1842 [(1488,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 1843 [(1810,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub9_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub9 = true := by decide +kernel

def _p_Chart0_Step3_sub10 : List BankStep := [
  .comb 1844 [(1779,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 1845 [(1214,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 3)])],
  .comb 1846 [(966,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 1847 [(1818,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub10_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub10 = true := by decide +kernel

def _p_Chart0_Step3_sub11 : List BankStep := [
  .comb 1848 [(1819,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 2)])],
  .comb 1849 [(1784,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 2)])],
  .comb 1850 [(1785,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1851 [(1790,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub11_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub11 = true := by decide +kernel

def _p_Chart0_Step3_sub12 : List BankStep := [
  .comb 1852 [(1822,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 2 3 1),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2)])],
  .comb 1853 [(1791,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 0 1 1 3 2 1),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 0 1 1 2 2 2)])],
  .comb 1854 [(1761,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 1 3 2)])],
  .comb 1855 [(1512,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub12_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub12 = true := by decide +kernel

def _p_Chart0_Step3_sub13 : List BankStep := [
  .comb 1856 [(1793,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 2 1)])],
  .comb 1857 [(842,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1858 [(845,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1859 [(1719,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub13_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub13 = true := by decide +kernel

def _p_Chart0_Step3_sub14 : List BankStep := [
  .comb 1860 [(987,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 1861 [(1724,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1862 [(1726,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 1863 [(1830,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub14_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub14 = true := by decide +kernel

def _p_Chart0_Step3_sub15 : List BankStep := [
  .comb 1864 [(991,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1865 [(887,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 3 2)])],
  .comb 1866 [(1059,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 1867 [(1542,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(617,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 1 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub15_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub15 = true := by decide +kernel

def _p_Chart0_Step3_sub16 : List BankStep := [
  .comb 1868 [(1672,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 2)])],
  .comb 1869 [(1548,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 2 1)])],
  .comb 1870 [(918,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1871 [(1676,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub16_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub16 = true := by decide +kernel

def _p_Chart0_Step3_sub17 : List BankStep := [
  .comb 1872 [(937,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 1873 [(318,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 2 2 1)])],
  .comb 1874 [(330,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 2 1)])],
  .comb 1875 [(1557,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub17_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub17 = true := by decide +kernel

def _p_Chart0_Step3_sub18 : List BankStep := [
  .comb 1876 [(1206,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 3 2)])],
  .comb 1877 [(1812,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1878 [(957,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1879 [(1751,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub18_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub18 = true := by decide +kernel

def _p_Chart0_Step3_sub19 : List BankStep := [
  .comb 1880 [(1753,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1881 [(1217,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 1882 [(968,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 1)])],
  .comb 1883 [(969,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub19_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub19 = true := by decide +kernel

def _p_Chart0_Step3_sub20 : List BankStep := [
  .comb 1884 [(970,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 2)])],
  .comb 1885 [(1849,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1886 [(1757,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 1 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 3)])],
  .comb 1887 [(1758,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub20_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub20 = true := by decide +kernel

def _p_Chart0_Step3_sub21 : List BankStep := [
  .comb 1888 [(1266,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])],
  .comb 1889 [(1696,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 1 3 2),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 1 1 2 1 3 3)])],
  .comb 1890 [(1568,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 3 2 1)])],
  .comb 1891 [(1855,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub21_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub21 = true := by decide +kernel

def _p_Chart0_Step3_sub22 : List BankStep := [
  .comb 1892 [(1361,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1)])],
  .comb 1893 [(816,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 2 1)])],
  .comb 1894 [(1763,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 0 2)])],
  .comb 1895 [(851,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub22_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub22 = true := by decide +kernel

def _p_Chart0_Step3_sub23 : List BankStep := [
  .comb 1896 [(1799,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1897 [(853,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 1898 [(1652,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 1899 [(997,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub23_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub23 = true := by decide +kernel

def _p_Chart0_Step3_sub24 : List BankStep := [
  .comb 1900 [(1742,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 1901 [(1606,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(619,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 2)])],
  .comb 1902 [(1744,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 1903 [(916,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub24_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub24 = true := by decide +kernel

def _p_Chart0_Step3_sub25 : List BankStep := [
  .comb 1904 [(1746,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 1905 [(1675,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1906 [(316,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 1 3 2)])],
  .comb 1907 [(1685,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub25_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub25 = true := by decide +kernel

def _p_Chart0_Step3_sub26 : List BankStep := [
  .comb 1908 [(950,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 1909 [(340,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 2)])],
  .comb 1910 [(344,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 1911 [(1494,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub26_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub26 = true := by decide +kernel

def _p_Chart0_Step3_sub27 : List BankStep := [
  .comb 1912 [(350,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 1)])],
  .comb 1913 [(1496,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 1914 [(962,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 1915 [(1224,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub27_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub27 = true := by decide +kernel

def _p_Chart0_Step3_sub28 : List BankStep := [
  .comb 1916 [(1755,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 3 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 2 3 2)])],
  .comb 1917 [(1847,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 1918 [(1257,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1919 [(1887,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub28_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub28 = true := by decide +kernel

def _p_Chart0_Step3_sub29 : List BankStep := [
  .comb 1920 [(977,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 1921 [(978,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 3 1)])],
  .comb 1922 [(794,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0])],
  .comb 1923 [(800,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub29_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub29 = true := by decide +kernel

def _p_Chart0_Step3_sub30 : List BankStep := [
  .comb 1924 [(980,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 1925 [(1636,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 1926 [(1358,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 2 3 2)])],
  .comb 1927 [(821,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub30_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub30 = true := by decide +kernel

def _p_Chart0_Step3_sub31 : List BankStep := [
  .comb 1928 [(1585,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1929 [(1862,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 1930 [(861,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1931 [(862,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub31_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub31 = true := by decide +kernel

def _p_Chart0_Step3_sub32 : List BankStep := [
  .comb 1932 [(1595,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1933 [(999,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 1)])],
  .comb 1934 [(869,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 1935 [(1001,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub32_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub32 = true := by decide +kernel

def _p_Chart0_Step3_sub33 : List BankStep := [
  .comb 1936 [(872,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 1 1)])],
  .comb 1937 [(1665,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 1 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 3)])],
  .comb 1938 [(883,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1939 [(1770,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub33_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub33 = true := by decide +kernel

def _p_Chart0_Step3_sub34 : List BankStep := [
  .comb 1940 [(1771,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(631,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 2)])],
  .comb 1941 [(1803,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 1942 [(914,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1943 [(1805,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub34_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub34 = true := by decide +kernel

def _p_Chart0_Step3_sub35 : List BankStep := [
  .comb 1944 [(1613,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 1945 [(314,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])],
  .comb 1946 [(1619,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 2 3 2)])],
  .comb 1947 [(1908,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub35_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub35 = true := by decide +kernel

def _p_Chart0_Step3_sub36 : List BankStep := [
  .comb 1948 [(339,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 2)])],
  .comb 1949 [(1877,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1950 [(953,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 1951 [(1492,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub36_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub36 = true := by decide +kernel

def _p_Chart0_Step3_sub37 : List BankStep := [
  .comb 1952 [(1910,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 1953 [(1493,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])],
  .comb 1954 [(1878,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1955 [(958,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub37_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub37 = true := by decide +kernel

def _p_Chart0_Step3_sub38 : List BankStep := [
  .comb 1956 [(347,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1957 [(1218,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2)])],
  .comb 1958 [(1916,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 1959 [(1917,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 3 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub38_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub38 = true := by decide +kernel

def _p_Chart0_Step3_sub39 : List BankStep := [
  .comb 1960 [(1255,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1961 [(1821,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 2)])],
  .comb 1962 [(976,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 1963 [(1922,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub39_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub39 = true := by decide +kernel

def _p_Chart0_Step3_sub40 : List BankStep := [
  .comb 1964 [(1924,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 0 1)])],
  .comb 1965 [(1823,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 0 3 1 1 2 1),_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 2 2)])],
  .comb 1966 [(1707,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1967 [(1355,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub40_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub40 = true := by decide +kernel

def _p_Chart0_Step3_sub41 : List BankStep := [
  .comb 1968 [(818,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 1 1)])],
  .comb 1969 [(819,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 1970 [(1586,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 1971 [(1653,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub41_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub41 = true := by decide +kernel

def _p_Chart0_Step3_sub42 : List BankStep := [
  .comb 1972 [(1596,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 1973 [(1934,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 3 1)])],
  .comb 1974 [(889,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 1975 [(1833,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub42_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub42 = true := by decide +kernel

def _p_Chart0_Step3_sub43 : List BankStep := [
  .comb 1976 [(1834,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(633,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 2)])],
  .comb 1977 [(1772,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1978 [(1773,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 1979 [(920,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub43_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub43 = true := by decide +kernel

def _p_Chart0_Step3_sub44 : List BankStep := [
  .comb 1980 [(1617,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 1981 [(1193,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])],
  .comb 1982 [(1620,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 2 3 1)])],
  .comb 1983 [(1558,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub44_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub44 = true := by decide +kernel

def _p_Chart0_Step3_sub45 : List BankStep := [
  .comb 1984 [(1560,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1985 [(1210,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 2)])],
  .comb 1986 [(1212,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 2 2)])],
  .comb 1987 [(1213,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub45_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub45 = true := by decide +kernel

def _p_Chart0_Step3_sub46 : List BankStep := [
  .comb 1988 [(963,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 1989 [(1220,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 3)])],
  .comb 1990 [(1960,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1991 [(1888,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub46_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub46 = true := by decide +kernel

def _p_Chart0_Step3_sub47 : List BankStep := [
  .comb 1992 [(1850,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 2)])],
  .comb 1993 [(1820,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 1994 [(1703,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 1995 [(1851,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub47_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub47 = true := by decide +kernel

def _p_Chart0_Step3_sub48 : List BankStep := [
  .comb 1996 [(1363,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 2 3 1)])],
  .comb 1997 [(823,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 1 1)])],
  .comb 1998 [(1970,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 1999 [(1655,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub48_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub48 = true := by decide +kernel

def _p_Chart0_Step3_sub49 : List BankStep := [
  .comb 2000 [(1534,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2001 [(876,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 1 1)])],
  .divGuard 2002 2001 0,
  .comb 2003 [(877,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub49_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub49 = true := by decide +kernel

def _p_Chart0_Step3_sub50 : List BankStep := [
  .comb 2004 [(879,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 2005 [(1738,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 3 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])],
  .comb 2006 [(881,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 2)])],
  .comb 2007 [(1802,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(647,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub50_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub50 = true := by decide +kernel

def _p_Chart0_Step3_sub51 : List BankStep := [
  .comb 2008 [(1673,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2009 [(1609,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2010 [(919,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2011 [(1677,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub51_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub51 = true := by decide +kernel

def _p_Chart0_Step3_sub52 : List BankStep := [
  .comb 2012 [(1616,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 2013 [(947,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2014 [(1207,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 3 2)])],
  .comb 2015 [(1950,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub52_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub52 = true := by decide +kernel

def _p_Chart0_Step3_sub53 : List BankStep := [
  .comb 2016 [(1209,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 1 1)])],
  .comb 2017 [(1956,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 2 3 1)])],
  .comb 2018 [(1955,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2019 [(1912,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub53_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub53 = true := by decide +kernel

def _p_Chart0_Step3_sub54 : List BankStep := [
  .comb 2020 [(1914,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 2021 [(1219,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 3 2 1)])],
  .comb 2022 [(1990,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 3)])],
  .comb 2023 [(1918,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub54_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub54 = true := by decide +kernel

def _p_Chart0_Step3_sub55 : List BankStep := [
  .comb 2024 [(1919,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2025 [(1961,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2026 [(1994,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 3 3 1)])],
  .comb 2027 [(1634,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub55_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub55 = true := by decide +kernel

def _p_Chart0_Step3_sub56 : List BankStep := [
  .comb 2028 [(979,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 2 1)])],
  .comb 2029 [(1965,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2030 [(1923,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0])],
  .comb 2031 [(1966,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 3 3 1),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub56_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub56 = true := by decide +kernel

def _p_Chart0_Step3_sub57 : List BankStep := [
  .comb 2032 [(1925,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 0 1 1 2 3 2)])],
  .comb 2033 [(1362,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1)])],
  .comb 2034 [(1367,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 2 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2035 [(1968,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub57_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub57 = true := by decide +kernel

def _p_Chart0_Step3_sub58 : List BankStep := [
  .comb 2036 [(1969,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 2037 [(1927,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 0 2)])],
  .comb 2038 [(1800,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2039 [(1590,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub58_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub58 = true := by decide +kernel

def _p_Chart0_Step3_sub59 : List BankStep := [
  .comb 2040 [(1898,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2041 [(864,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 1 1)])],
  .divGuard 2042 2041 3,
  .comb 2043 [(865,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub59_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub59 = true := by decide +kernel

def _p_Chart0_Step3_sub60 : List BankStep := [
  .comb 2044 [(866,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2045 [(1936,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 0 1)])],
  .comb 2046 [(891,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2047 [(1741,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub60_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub60 = true := by decide +kernel

def _p_Chart0_Step3_sub61 : List BankStep := [
  .comb 2048 [(1668,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(629,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 2)])],
  .comb 2049 [(1868,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 2050 [(1869,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 3 1)])],
  .comb 2051 [(921,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub61_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub61 = true := by decide +kernel

def _p_Chart0_Step3_sub62 : List BankStep := [
  .comb 2052 [(1678,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 2053 [(1686,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 2 3 1)])],
  .comb 2054 [(1559,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2055 [(1561,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub62_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub62 = true := by decide +kernel

def _p_Chart0_Step3_sub63 : List BankStep := [
  .comb 2056 [(1954,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2057 [(352,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 2 2)])],
  .comb 2058 [(1986,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 2 2)])],
  .comb 2059 [(356,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub63_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub63 = true := by decide +kernel

def _p_Chart0_Step3_sub64 : List BankStep := [
  .comb 2060 [(965,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2061 [(1225,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 2 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 2 2)])],
  .comb 2062 [(2023,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2063 [(1886,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub64_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub64 = true := by decide +kernel

def _p_Chart0_Step3_sub65 : List BankStep := [
  .comb 2064 [(1991,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 2)])],
  .comb 2065 [(1992,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 2066 [(971,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2067 [(1889,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub65_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub65 = true := by decide +kernel

def _p_Chart0_Step3_sub66 : List BankStep := [
  .comb 2068 [(2027,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 2069 [(1890,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 0 2 1 2 3 1),_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 0 1 1 3 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2070 [(981,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2071 [(812,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 1 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub66_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub66 = true := by decide +kernel

def _p_Chart0_Step3_sub67 : List BankStep := [
  .comb 2072 [(982,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 2 1)])],
  .comb 2073 [(1365,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 2 3 1)])],
  .comb 2074 [(1861,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 2075 [(1928,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub67_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub67 = true := by decide +kernel

def _p_Chart0_Step3_sub68 : List BankStep := [
  .comb 2076 [(1531,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2077 [(873,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2078 [(880,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 2079 [(2006,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub68_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub68 = true := by decide +kernel

def _p_Chart0_Step3_sub69 : List BankStep := [
  .comb 2080 [(1664,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 1 3 2)])],
  .comb 2081 [(885,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2082 [(1900,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 2083 [(1901,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(645,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub69_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub69 = true := by decide +kernel

def _p_Chart0_Step3_sub70 : List BankStep := [
  .comb 2084 [(2008,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2085 [(2009,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2086 [(922,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2087 [(1679,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub70_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub70 = true := by decide +kernel

def _p_Chart0_Step3_sub71 : List BankStep := [
  .comb 2088 [(1618,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])],
  .comb 2089 [(1194,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 3 1)])],
  .comb 2090 [(1687,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2091 [(1621,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub71_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub71 = true := by decide +kernel

def _p_Chart0_Step3_sub72 : List BankStep := [
  .comb 2092 [(2014,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 3 2)])],
  .comb 2093 [(1211,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 1 1)])],
  .comb 2094 [(1987,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 2 2)])],
  .comb 2095 [(2059,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub72_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub72 = true := by decide +kernel

def _p_Chart0_Step3_sub73 : List BankStep := [
  .comb 2096 [(964,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2097 [(1221,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 3 2 1)])],
  .comb 2098 [(2060,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2099 [(2022,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub73_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub73 = true := by decide +kernel

def _p_Chart0_Step3_sub74 : List BankStep := [
  .comb 2100 [(2062,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 3 1)])],
  .comb 2101 [(2063,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2102 [(1993,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2103 [(2026,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 1 2 2 2 3 1),_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m3 1 1 2 3 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub74_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub74 = true := by decide +kernel

def _p_Chart0_Step3_sub75 : List BankStep := [
  .comb 2104 [(2068,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 3 2)])],
  .comb 2105 [(2069,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2106 [(2071,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0])],
  .comb 2107 [(2031,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub75_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub75 = true := by decide +kernel

def _p_Chart0_Step3_sub76 : List BankStep := [
  .comb 2108 [(983,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 2 1)])],
  .comb 2109 [(984,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 2 1)])],
  .comb 2110 [(2032,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 3 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 2 3 2)])],
  .comb 2111 [(1997,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 1 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub76_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub76 = true := by decide +kernel

def _p_Chart0_Step3_sub77 : List BankStep := [
  .comb 2112 [(985,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2113 [(1829,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2114 [(1768,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2115 [(1527,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub77_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub77 = true := by decide +kernel

def _p_Chart0_Step3_sub78 : List BankStep := [
  .comb 2116 [(989,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 2 2 1)])],
  .comb 2117 [(1003,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2118 [(874,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2119 [(878,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub78_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub78 = true := by decide +kernel

def _p_Chart0_Step3_sub79 : List BankStep := [
  .comb 2120 [(1602,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 3 1 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 2 3 1)])],
  .comb 2121 [(2047,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 2122 [(2048,[_p_Chart0_Step3_tP 1 _p_Chart0_Step3_m0]),(643,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 2 3 2)])],
  .comb 2123 [(1835,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub79_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub79 = true := by decide +kernel

def _p_Chart0_Step3_sub80 : List BankStep := [
  .comb 2124 [(1836,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2125 [(1837,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2126 [(912,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2127 [(932,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub80_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub80 = true := by decide +kernel

def _p_Chart0_Step3_sub81 : List BankStep := [
  .comb 2128 [(1192,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 2)])],
  .comb 2129 [(1554,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 1)])],
  .comb 2130 [(1489,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2131 [(1198,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub81_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub81 = true := by decide +kernel

def _p_Chart0_Step3_sub82 : List BankStep := [
  .comb 2132 [(1555,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2)])],
  .comb 2133 [(1750,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 3 2)])],
  .comb 2134 [(1490,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 2135 [(1876,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub82_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub82 = true := by decide +kernel

def _p_Chart0_Step3_sub83 : List BankStep := [
  .comb 2136 [(2092,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2137 [(1216,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 3)])],
  .comb 2138 [(1958,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2139 [(1848,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub83_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub83 = true := by decide +kernel

def _p_Chart0_Step3_sub84 : List BankStep := [
  .comb 2140 [(1885,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 3 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 2 2 2)])],
  .comb 2141 [(2064,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2142 [(2067,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 2143 [(974,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub84_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub84 = true := by decide +kernel

def _p_Chart0_Step3_sub85 : List BankStep := [
  .comb 2144 [(1760,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 2 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 1)])],
  .comb 2145 [(1852,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2)])],
  .comb 2146 [(1853,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 3 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 2 2)])],
  .comb 2147 [(1854,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 0 2 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub85_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub85 = true := by decide +kernel

def _p_Chart0_Step3_sub86 : List BankStep := [
  .comb 2148 [(1891,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m3 0 2 1 2 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 1 1 2 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 3 2 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 2 2 2)])],
  .comb 2149 [(1354,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 1 3 2)])],
  .comb 2150 [(1893,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m1 2 1)])],
  .comb 2151 [(1366,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub86_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub86 = true := by decide +kernel

def _p_Chart0_Step3_sub87 : List BankStep := [
  .comb 2152 [(852,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])],
  .comb 2153 [(855,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 1)])],
  .comb 2154 [(1651,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 1 1)])],
  .comb 2155 [(1971,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub87_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub87 = true := by decide +kernel

def _p_Chart0_Step3_sub88 : List BankStep := [
  .comb 2156 [(1999,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2157 [(1769,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 2158 [(993,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 2159 [(995,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub88_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub88 = true := by decide +kernel

def _p_Chart0_Step3_sub89 : List BankStep := [
  .comb 2160 [(1736,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 3 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 2 3 3)])],
  .comb 2161 [(1867,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(623,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 2 1 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 1 2),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 1)])],
  .comb 2162 [(627,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0])],
  .comb 2163 [(661,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 3 2)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub89_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub89 = true := by decide +kernel

def _p_Chart0_Step3_sub90 : List BankStep := [
  .comb 2164 [(678,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m1 2 3),_p_Chart0_Step3_tP 2 (_p_Chart0_Step3_m2 2 2 3 1)])],
  .comb 2165 [(683,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 1 3 2),_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m1 3 3)])],
  .comb 2166 [(690,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 1 (_p_Chart0_Step3_m1 2 3),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 2167 [(695,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 1 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub90_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub90 = true := by decide +kernel

def _p_Chart0_Step3_sub91 : List BankStep := [
  .comb 2168 [(698,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 2 3),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1)])],
  .comb 2169 [(731,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 3)])],
  .comb 2170 [(734,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 3),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])],
  .comb 2171 [(752,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 3 3)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub91_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub91 = true := by decide +kernel

def _p_Chart0_Step3_sub92 : List BankStep := [
  .comb 2172 [(755,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 2 3),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 2 2 3 1)])],
  .comb 2173 [(1502,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 1 1 1 3 2)])],
  .comb 2174 [(1856,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 2 1)])],
  .comb 2175 [(2150,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 0 1 2 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub92_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub92 = true := by decide +kernel

def _p_Chart0_Step3_sub93 : List BankStep := [
  .comb 2176 [(1576,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 2)])],
  .comb 2177 [(1513,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 2)])],
  .comb 2178 [(1825,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])],
  .comb 2179 [(1826,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub93_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub93 = true := by decide +kernel

def _p_Chart0_Step3_sub94 : List BankStep := [
  .comb 2180 [(1795,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 1 3 1)])],
  .comb 2181 [(1796,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 2)])],
  .comb 2182 [(1764,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 2 3 2)])],
  .comb 2183 [(1765,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub94_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub94 = true := by decide +kernel

def _p_Chart0_Step3_sub95 : List BankStep := [
  .comb 2184 [(1895,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 1 2 2 3 2)])],
  .comb 2185 [(2039,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 2)])],
  .comb 2186 [(1863,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 1 1 3 1)])],
  .comb 2187 [(2157,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 0 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub95_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub95 = true := by decide +kernel

def _p_Chart0_Step3_sub96 : List BankStep := [
  .comb 2188 [(2115,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 2 3 1)])],
  .comb 2189 [(1865,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 1 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m2 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m2 2 1 3 2)])],
  .comb 2190 [(897,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])],
  .comb 2191 [(900,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 2 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 1 1 2 2 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub96_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub96 = true := by decide +kernel

def _p_Chart0_Step3_sub97 : List BankStep := [
  .comb 2192 [(902,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 2 3 1)])],
  .comb 2193 [(910,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 1 1 3 2),_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 2 3 1),_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 0 2 2 1 3 2)])],
  .comb 2194 [(1804,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2195 [(1745,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub97_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub97 = true := by decide +kernel

def _p_Chart0_Step3_sub98 : List BankStep := [
  .comb 2196 [(1774,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 2 2 1 3 1)])],
  .comb 2197 [(1870,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 2 1 1 2 1 3 1)])],
  .comb 2198 [(1806,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 1)])],
  .comb 2199 [(1747,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub98_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub98 = true := by decide +kernel

def _p_Chart0_Step3_sub99 : List BankStep := [
  .comb 2200 [(1775,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m3 1 2 2 1 3 1)])],
  .comb 2201 [(1871,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2202 [(1807,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tP 1 (_p_Chart0_Step3_m4 0 1 1 1 2 1 3 1)])],
  .comb 2203 [(1748,[_p_Chart0_Step3_tN 0 _p_Chart0_Step3_m0]),(625,[_p_Chart0_Step3_tN 0 (_p_Chart0_Step3_m3 0 2 2 1 3 1)])]
]

set_option maxRecDepth 262144 in
set_option maxHeartbeats 32000000 in
private theorem sub99_ok : checkStepChunk bank (deg3Guards 0) _p_Chart0_Step3_sub99 = true := by decide +kernel

def stepChunk3 : List BankStep := _p_Chart0_Step3_sub0 ++ _p_Chart0_Step3_sub1 ++ _p_Chart0_Step3_sub2 ++ _p_Chart0_Step3_sub3 ++ _p_Chart0_Step3_sub4 ++ _p_Chart0_Step3_sub5 ++ _p_Chart0_Step3_sub6 ++ _p_Chart0_Step3_sub7 ++ _p_Chart0_Step3_sub8 ++ _p_Chart0_Step3_sub9 ++ _p_Chart0_Step3_sub10 ++ _p_Chart0_Step3_sub11 ++ _p_Chart0_Step3_sub12 ++ _p_Chart0_Step3_sub13 ++ _p_Chart0_Step3_sub14 ++ _p_Chart0_Step3_sub15 ++ _p_Chart0_Step3_sub16 ++ _p_Chart0_Step3_sub17 ++ _p_Chart0_Step3_sub18 ++ _p_Chart0_Step3_sub19 ++ _p_Chart0_Step3_sub20 ++ _p_Chart0_Step3_sub21 ++ _p_Chart0_Step3_sub22 ++ _p_Chart0_Step3_sub23 ++ _p_Chart0_Step3_sub24 ++ _p_Chart0_Step3_sub25 ++ _p_Chart0_Step3_sub26 ++ _p_Chart0_Step3_sub27 ++ _p_Chart0_Step3_sub28 ++ _p_Chart0_Step3_sub29 ++ _p_Chart0_Step3_sub30 ++ _p_Chart0_Step3_sub31 ++ _p_Chart0_Step3_sub32 ++ _p_Chart0_Step3_sub33 ++ _p_Chart0_Step3_sub34 ++ _p_Chart0_Step3_sub35 ++ _p_Chart0_Step3_sub36 ++ _p_Chart0_Step3_sub37 ++ _p_Chart0_Step3_sub38 ++ _p_Chart0_Step3_sub39 ++ _p_Chart0_Step3_sub40 ++ _p_Chart0_Step3_sub41 ++ _p_Chart0_Step3_sub42 ++ _p_Chart0_Step3_sub43 ++ _p_Chart0_Step3_sub44 ++ _p_Chart0_Step3_sub45 ++ _p_Chart0_Step3_sub46 ++ _p_Chart0_Step3_sub47 ++ _p_Chart0_Step3_sub48 ++ _p_Chart0_Step3_sub49 ++ _p_Chart0_Step3_sub50 ++ _p_Chart0_Step3_sub51 ++ _p_Chart0_Step3_sub52 ++ _p_Chart0_Step3_sub53 ++ _p_Chart0_Step3_sub54 ++ _p_Chart0_Step3_sub55 ++ _p_Chart0_Step3_sub56 ++ _p_Chart0_Step3_sub57 ++ _p_Chart0_Step3_sub58 ++ _p_Chart0_Step3_sub59 ++ _p_Chart0_Step3_sub60 ++ _p_Chart0_Step3_sub61 ++ _p_Chart0_Step3_sub62 ++ _p_Chart0_Step3_sub63 ++ _p_Chart0_Step3_sub64 ++ _p_Chart0_Step3_sub65 ++ _p_Chart0_Step3_sub66 ++ _p_Chart0_Step3_sub67 ++ _p_Chart0_Step3_sub68 ++ _p_Chart0_Step3_sub69 ++ _p_Chart0_Step3_sub70 ++ _p_Chart0_Step3_sub71 ++ _p_Chart0_Step3_sub72 ++ _p_Chart0_Step3_sub73 ++ _p_Chart0_Step3_sub74 ++ _p_Chart0_Step3_sub75 ++ _p_Chart0_Step3_sub76 ++ _p_Chart0_Step3_sub77 ++ _p_Chart0_Step3_sub78 ++ _p_Chart0_Step3_sub79 ++ _p_Chart0_Step3_sub80 ++ _p_Chart0_Step3_sub81 ++ _p_Chart0_Step3_sub82 ++ _p_Chart0_Step3_sub83 ++ _p_Chart0_Step3_sub84 ++ _p_Chart0_Step3_sub85 ++ _p_Chart0_Step3_sub86 ++ _p_Chart0_Step3_sub87 ++ _p_Chart0_Step3_sub88 ++ _p_Chart0_Step3_sub89 ++ _p_Chart0_Step3_sub90 ++ _p_Chart0_Step3_sub91 ++ _p_Chart0_Step3_sub92 ++ _p_Chart0_Step3_sub93 ++ _p_Chart0_Step3_sub94 ++ _p_Chart0_Step3_sub95 ++ _p_Chart0_Step3_sub96 ++ _p_Chart0_Step3_sub97 ++ _p_Chart0_Step3_sub98 ++ _p_Chart0_Step3_sub99

theorem step3_ok : checkStepChunk bank (deg3Guards 0) stepChunk3 = true := by
  unfold stepChunk3 checkStepChunk
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨sub0_ok, sub1_ok⟩, sub2_ok⟩, sub3_ok⟩, sub4_ok⟩, sub5_ok⟩, sub6_ok⟩, sub7_ok⟩, sub8_ok⟩, sub9_ok⟩, sub10_ok⟩, sub11_ok⟩, sub12_ok⟩, sub13_ok⟩, sub14_ok⟩, sub15_ok⟩, sub16_ok⟩, sub17_ok⟩, sub18_ok⟩, sub19_ok⟩, sub20_ok⟩, sub21_ok⟩, sub22_ok⟩, sub23_ok⟩, sub24_ok⟩, sub25_ok⟩, sub26_ok⟩, sub27_ok⟩, sub28_ok⟩, sub29_ok⟩, sub30_ok⟩, sub31_ok⟩, sub32_ok⟩, sub33_ok⟩, sub34_ok⟩, sub35_ok⟩, sub36_ok⟩, sub37_ok⟩, sub38_ok⟩, sub39_ok⟩, sub40_ok⟩, sub41_ok⟩, sub42_ok⟩, sub43_ok⟩, sub44_ok⟩, sub45_ok⟩, sub46_ok⟩, sub47_ok⟩, sub48_ok⟩, sub49_ok⟩, sub50_ok⟩, sub51_ok⟩, sub52_ok⟩, sub53_ok⟩, sub54_ok⟩, sub55_ok⟩, sub56_ok⟩, sub57_ok⟩, sub58_ok⟩, sub59_ok⟩, sub60_ok⟩, sub61_ok⟩, sub62_ok⟩, sub63_ok⟩, sub64_ok⟩, sub65_ok⟩, sub66_ok⟩, sub67_ok⟩, sub68_ok⟩, sub69_ok⟩, sub70_ok⟩, sub71_ok⟩, sub72_ok⟩, sub73_ok⟩, sub74_ok⟩, sub75_ok⟩, sub76_ok⟩, sub77_ok⟩, sub78_ok⟩, sub79_ok⟩, sub80_ok⟩, sub81_ok⟩, sub82_ok⟩, sub83_ok⟩, sub84_ok⟩, sub85_ok⟩, sub86_ok⟩, sub87_ok⟩, sub88_ok⟩, sub89_ok⟩, sub90_ok⟩, sub91_ok⟩, sub92_ok⟩, sub93_ok⟩, sub94_ok⟩, sub95_ok⟩, sub96_ok⟩, sub97_ok⟩, sub98_ok⟩, sub99_ok⟩

end IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3.Chart0
