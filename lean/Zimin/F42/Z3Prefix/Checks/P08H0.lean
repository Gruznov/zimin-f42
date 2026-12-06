import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P08H0`: IDs 2048 … 2175

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 8 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P08H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2048, by decide⟩,⟨2049, by decide⟩,⟨2050, by decide⟩,⟨2051, by decide⟩,⟨2052, by decide⟩,⟨2053, by decide⟩,⟨2054, by decide⟩,⟨2055, by decide⟩,⟨2056, by decide⟩,⟨2057, by decide⟩,⟨2058, by decide⟩,⟨2059, by decide⟩,⟨2060, by decide⟩,⟨2061, by decide⟩,⟨2062, by decide⟩,⟨2063, by decide⟩]
def part1 : List (Fin 77381) := [⟨2064, by decide⟩,⟨2065, by decide⟩,⟨2066, by decide⟩,⟨2067, by decide⟩,⟨2068, by decide⟩,⟨2069, by decide⟩,⟨2070, by decide⟩,⟨2071, by decide⟩,⟨2072, by decide⟩,⟨2073, by decide⟩,⟨2074, by decide⟩,⟨2075, by decide⟩,⟨2076, by decide⟩,⟨2077, by decide⟩,⟨2078, by decide⟩,⟨2079, by decide⟩]
def part2 : List (Fin 77381) := [⟨2080, by decide⟩,⟨2081, by decide⟩,⟨2082, by decide⟩,⟨2083, by decide⟩,⟨2084, by decide⟩,⟨2085, by decide⟩,⟨2086, by decide⟩,⟨2087, by decide⟩,⟨2088, by decide⟩,⟨2089, by decide⟩,⟨2090, by decide⟩,⟨2091, by decide⟩,⟨2092, by decide⟩,⟨2093, by decide⟩,⟨2094, by decide⟩,⟨2095, by decide⟩]
def part3 : List (Fin 77381) := [⟨2096, by decide⟩,⟨2097, by decide⟩,⟨2098, by decide⟩,⟨2099, by decide⟩,⟨2100, by decide⟩,⟨2101, by decide⟩,⟨2102, by decide⟩,⟨2103, by decide⟩,⟨2104, by decide⟩,⟨2105, by decide⟩,⟨2106, by decide⟩,⟨2107, by decide⟩,⟨2108, by decide⟩,⟨2109, by decide⟩,⟨2110, by decide⟩,⟨2111, by decide⟩]
def part4 : List (Fin 77381) := [⟨2112, by decide⟩,⟨2113, by decide⟩,⟨2114, by decide⟩,⟨2115, by decide⟩,⟨2116, by decide⟩,⟨2117, by decide⟩,⟨2118, by decide⟩,⟨2119, by decide⟩,⟨2120, by decide⟩,⟨2121, by decide⟩,⟨2122, by decide⟩,⟨2123, by decide⟩,⟨2124, by decide⟩,⟨2125, by decide⟩,⟨2126, by decide⟩,⟨2127, by decide⟩]
def part5 : List (Fin 77381) := [⟨2128, by decide⟩,⟨2129, by decide⟩,⟨2130, by decide⟩,⟨2131, by decide⟩,⟨2132, by decide⟩,⟨2133, by decide⟩,⟨2134, by decide⟩,⟨2135, by decide⟩,⟨2136, by decide⟩,⟨2137, by decide⟩,⟨2138, by decide⟩,⟨2139, by decide⟩,⟨2140, by decide⟩,⟨2141, by decide⟩,⟨2142, by decide⟩,⟨2143, by decide⟩]
def part6 : List (Fin 77381) := [⟨2144, by decide⟩,⟨2145, by decide⟩,⟨2146, by decide⟩,⟨2147, by decide⟩,⟨2148, by decide⟩,⟨2149, by decide⟩,⟨2150, by decide⟩,⟨2151, by decide⟩,⟨2152, by decide⟩,⟨2153, by decide⟩,⟨2154, by decide⟩,⟨2155, by decide⟩,⟨2156, by decide⟩,⟨2157, by decide⟩,⟨2158, by decide⟩,⟨2159, by decide⟩]
def part7 : List (Fin 77381) := [⟨2160, by decide⟩,⟨2161, by decide⟩,⟨2162, by decide⟩,⟨2163, by decide⟩,⟨2164, by decide⟩,⟨2165, by decide⟩,⟨2166, by decide⟩,⟨2167, by decide⟩,⟨2168, by decide⟩,⟨2169, by decide⟩,⟨2170, by decide⟩,⟨2171, by decide⟩,⟨2172, by decide⟩,⟨2173, by decide⟩,⟨2174, by decide⟩,⟨2175, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨8, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨8, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P08H0
