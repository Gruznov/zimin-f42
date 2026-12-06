import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P08H1`: IDs 2176 … 2303

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 8 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P08H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2176, by decide⟩,⟨2177, by decide⟩,⟨2178, by decide⟩,⟨2179, by decide⟩,⟨2180, by decide⟩,⟨2181, by decide⟩,⟨2182, by decide⟩,⟨2183, by decide⟩,⟨2184, by decide⟩,⟨2185, by decide⟩,⟨2186, by decide⟩,⟨2187, by decide⟩,⟨2188, by decide⟩,⟨2189, by decide⟩,⟨2190, by decide⟩,⟨2191, by decide⟩]
def part1 : List (Fin 77381) := [⟨2192, by decide⟩,⟨2193, by decide⟩,⟨2194, by decide⟩,⟨2195, by decide⟩,⟨2196, by decide⟩,⟨2197, by decide⟩,⟨2198, by decide⟩,⟨2199, by decide⟩,⟨2200, by decide⟩,⟨2201, by decide⟩,⟨2202, by decide⟩,⟨2203, by decide⟩,⟨2204, by decide⟩,⟨2205, by decide⟩,⟨2206, by decide⟩,⟨2207, by decide⟩]
def part2 : List (Fin 77381) := [⟨2208, by decide⟩,⟨2209, by decide⟩,⟨2210, by decide⟩,⟨2211, by decide⟩,⟨2212, by decide⟩,⟨2213, by decide⟩,⟨2214, by decide⟩,⟨2215, by decide⟩,⟨2216, by decide⟩,⟨2217, by decide⟩,⟨2218, by decide⟩,⟨2219, by decide⟩,⟨2220, by decide⟩,⟨2221, by decide⟩,⟨2222, by decide⟩,⟨2223, by decide⟩]
def part3 : List (Fin 77381) := [⟨2224, by decide⟩,⟨2225, by decide⟩,⟨2226, by decide⟩,⟨2227, by decide⟩,⟨2228, by decide⟩,⟨2229, by decide⟩,⟨2230, by decide⟩,⟨2231, by decide⟩,⟨2232, by decide⟩,⟨2233, by decide⟩,⟨2234, by decide⟩,⟨2235, by decide⟩,⟨2236, by decide⟩,⟨2237, by decide⟩,⟨2238, by decide⟩,⟨2239, by decide⟩]
def part4 : List (Fin 77381) := [⟨2240, by decide⟩,⟨2241, by decide⟩,⟨2242, by decide⟩,⟨2243, by decide⟩,⟨2244, by decide⟩,⟨2245, by decide⟩,⟨2246, by decide⟩,⟨2247, by decide⟩,⟨2248, by decide⟩,⟨2249, by decide⟩,⟨2250, by decide⟩,⟨2251, by decide⟩,⟨2252, by decide⟩,⟨2253, by decide⟩,⟨2254, by decide⟩,⟨2255, by decide⟩]
def part5 : List (Fin 77381) := [⟨2256, by decide⟩,⟨2257, by decide⟩,⟨2258, by decide⟩,⟨2259, by decide⟩,⟨2260, by decide⟩,⟨2261, by decide⟩,⟨2262, by decide⟩,⟨2263, by decide⟩,⟨2264, by decide⟩,⟨2265, by decide⟩,⟨2266, by decide⟩,⟨2267, by decide⟩,⟨2268, by decide⟩,⟨2269, by decide⟩,⟨2270, by decide⟩,⟨2271, by decide⟩]
def part6 : List (Fin 77381) := [⟨2272, by decide⟩,⟨2273, by decide⟩,⟨2274, by decide⟩,⟨2275, by decide⟩,⟨2276, by decide⟩,⟨2277, by decide⟩,⟨2278, by decide⟩,⟨2279, by decide⟩,⟨2280, by decide⟩,⟨2281, by decide⟩,⟨2282, by decide⟩,⟨2283, by decide⟩,⟨2284, by decide⟩,⟨2285, by decide⟩,⟨2286, by decide⟩,⟨2287, by decide⟩]
def part7 : List (Fin 77381) := [⟨2288, by decide⟩,⟨2289, by decide⟩,⟨2290, by decide⟩,⟨2291, by decide⟩,⟨2292, by decide⟩,⟨2293, by decide⟩,⟨2294, by decide⟩,⟨2295, by decide⟩,⟨2296, by decide⟩,⟨2297, by decide⟩,⟨2298, by decide⟩,⟨2299, by decide⟩,⟨2300, by decide⟩,⟨2301, by decide⟩,⟨2302, by decide⟩,⟨2303, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨8, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨8, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P08H1
