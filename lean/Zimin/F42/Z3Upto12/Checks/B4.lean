import Zimin.F42.Z3Upto12.Rows12

/-!
# Z3Upto12 — check module `B4`: IDs 2011 … 2138

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the extended table
and every live child below 4219 (`brOkQN`), over `List.range' 2011 128`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.B4
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022, 2023, 2024, 2025, 2026]
def part1 : List ℕ := [2027, 2028, 2029, 2030, 2031, 2032, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042]
def part2 : List ℕ := [2043, 2044, 2045, 2046, 2047, 2048, 2049, 2050, 2051, 2052, 2053, 2054, 2055, 2056, 2057, 2058]
def part3 : List ℕ := [2059, 2060, 2061, 2062, 2063, 2064, 2065, 2066, 2067, 2068, 2069, 2070, 2071, 2072, 2073, 2074]
def part4 : List ℕ := [2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090]
def part5 : List ℕ := [2091, 2092, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105, 2106]
def part6 : List ℕ := [2107, 2108, 2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120, 2121, 2122]
def part7 : List ℕ := [2123, 2124, 2125, 2126, 2127, 2128, 2129, 2130, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 2011 128 := by decide
theorem part0_checked : part0.all brOkQN = true := by decide
theorem part1_checked : part1.all brOkQN = true := by decide
theorem part2_checked : part2.all brOkQN = true := by decide
theorem part3_checked : part3.all brOkQN = true := by decide
theorem part4_checked : part4.all brOkQN = true := by decide
theorem part5_checked : part5.all brOkQN = true := by decide
theorem part6_checked : part6.all brOkQN = true := by decide
theorem part7_checked : part7.all brOkQN = true := by decide
theorem chunk_checked : (List.range' 2011 128).all brOkQN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkQN part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true brOkQN part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true brOkQN part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true brOkQN part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true brOkQN part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true brOkQN part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true brOkQN part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.B4
