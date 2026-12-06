import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P09H0`: IDs 2304 … 2431

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 9 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P09H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2304, by decide⟩,⟨2305, by decide⟩,⟨2306, by decide⟩,⟨2307, by decide⟩,⟨2308, by decide⟩,⟨2309, by decide⟩,⟨2310, by decide⟩,⟨2311, by decide⟩,⟨2312, by decide⟩,⟨2313, by decide⟩,⟨2314, by decide⟩,⟨2315, by decide⟩,⟨2316, by decide⟩,⟨2317, by decide⟩,⟨2318, by decide⟩,⟨2319, by decide⟩]
def part1 : List (Fin 77381) := [⟨2320, by decide⟩,⟨2321, by decide⟩,⟨2322, by decide⟩,⟨2323, by decide⟩,⟨2324, by decide⟩,⟨2325, by decide⟩,⟨2326, by decide⟩,⟨2327, by decide⟩,⟨2328, by decide⟩,⟨2329, by decide⟩,⟨2330, by decide⟩,⟨2331, by decide⟩,⟨2332, by decide⟩,⟨2333, by decide⟩,⟨2334, by decide⟩,⟨2335, by decide⟩]
def part2 : List (Fin 77381) := [⟨2336, by decide⟩,⟨2337, by decide⟩,⟨2338, by decide⟩,⟨2339, by decide⟩,⟨2340, by decide⟩,⟨2341, by decide⟩,⟨2342, by decide⟩,⟨2343, by decide⟩,⟨2344, by decide⟩,⟨2345, by decide⟩,⟨2346, by decide⟩,⟨2347, by decide⟩,⟨2348, by decide⟩,⟨2349, by decide⟩,⟨2350, by decide⟩,⟨2351, by decide⟩]
def part3 : List (Fin 77381) := [⟨2352, by decide⟩,⟨2353, by decide⟩,⟨2354, by decide⟩,⟨2355, by decide⟩,⟨2356, by decide⟩,⟨2357, by decide⟩,⟨2358, by decide⟩,⟨2359, by decide⟩,⟨2360, by decide⟩,⟨2361, by decide⟩,⟨2362, by decide⟩,⟨2363, by decide⟩,⟨2364, by decide⟩,⟨2365, by decide⟩,⟨2366, by decide⟩,⟨2367, by decide⟩]
def part4 : List (Fin 77381) := [⟨2368, by decide⟩,⟨2369, by decide⟩,⟨2370, by decide⟩,⟨2371, by decide⟩,⟨2372, by decide⟩,⟨2373, by decide⟩,⟨2374, by decide⟩,⟨2375, by decide⟩,⟨2376, by decide⟩,⟨2377, by decide⟩,⟨2378, by decide⟩,⟨2379, by decide⟩,⟨2380, by decide⟩,⟨2381, by decide⟩,⟨2382, by decide⟩,⟨2383, by decide⟩]
def part5 : List (Fin 77381) := [⟨2384, by decide⟩,⟨2385, by decide⟩,⟨2386, by decide⟩,⟨2387, by decide⟩,⟨2388, by decide⟩,⟨2389, by decide⟩,⟨2390, by decide⟩,⟨2391, by decide⟩,⟨2392, by decide⟩,⟨2393, by decide⟩,⟨2394, by decide⟩,⟨2395, by decide⟩,⟨2396, by decide⟩,⟨2397, by decide⟩,⟨2398, by decide⟩,⟨2399, by decide⟩]
def part6 : List (Fin 77381) := [⟨2400, by decide⟩,⟨2401, by decide⟩,⟨2402, by decide⟩,⟨2403, by decide⟩,⟨2404, by decide⟩,⟨2405, by decide⟩,⟨2406, by decide⟩,⟨2407, by decide⟩,⟨2408, by decide⟩,⟨2409, by decide⟩,⟨2410, by decide⟩,⟨2411, by decide⟩,⟨2412, by decide⟩,⟨2413, by decide⟩,⟨2414, by decide⟩,⟨2415, by decide⟩]
def part7 : List (Fin 77381) := [⟨2416, by decide⟩,⟨2417, by decide⟩,⟨2418, by decide⟩,⟨2419, by decide⟩,⟨2420, by decide⟩,⟨2421, by decide⟩,⟨2422, by decide⟩,⟨2423, by decide⟩,⟨2424, by decide⟩,⟨2425, by decide⟩,⟨2426, by decide⟩,⟨2427, by decide⟩,⟨2428, by decide⟩,⟨2429, by decide⟩,⟨2430, by decide⟩,⟨2431, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨9, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨9, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P09H0
