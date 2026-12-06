import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P09H1`: IDs 2432 … 2559

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 9 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P09H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2432, by decide⟩,⟨2433, by decide⟩,⟨2434, by decide⟩,⟨2435, by decide⟩,⟨2436, by decide⟩,⟨2437, by decide⟩,⟨2438, by decide⟩,⟨2439, by decide⟩,⟨2440, by decide⟩,⟨2441, by decide⟩,⟨2442, by decide⟩,⟨2443, by decide⟩,⟨2444, by decide⟩,⟨2445, by decide⟩,⟨2446, by decide⟩,⟨2447, by decide⟩]
def part1 : List (Fin 77381) := [⟨2448, by decide⟩,⟨2449, by decide⟩,⟨2450, by decide⟩,⟨2451, by decide⟩,⟨2452, by decide⟩,⟨2453, by decide⟩,⟨2454, by decide⟩,⟨2455, by decide⟩,⟨2456, by decide⟩,⟨2457, by decide⟩,⟨2458, by decide⟩,⟨2459, by decide⟩,⟨2460, by decide⟩,⟨2461, by decide⟩,⟨2462, by decide⟩,⟨2463, by decide⟩]
def part2 : List (Fin 77381) := [⟨2464, by decide⟩,⟨2465, by decide⟩,⟨2466, by decide⟩,⟨2467, by decide⟩,⟨2468, by decide⟩,⟨2469, by decide⟩,⟨2470, by decide⟩,⟨2471, by decide⟩,⟨2472, by decide⟩,⟨2473, by decide⟩,⟨2474, by decide⟩,⟨2475, by decide⟩,⟨2476, by decide⟩,⟨2477, by decide⟩,⟨2478, by decide⟩,⟨2479, by decide⟩]
def part3 : List (Fin 77381) := [⟨2480, by decide⟩,⟨2481, by decide⟩,⟨2482, by decide⟩,⟨2483, by decide⟩,⟨2484, by decide⟩,⟨2485, by decide⟩,⟨2486, by decide⟩,⟨2487, by decide⟩,⟨2488, by decide⟩,⟨2489, by decide⟩,⟨2490, by decide⟩,⟨2491, by decide⟩,⟨2492, by decide⟩,⟨2493, by decide⟩,⟨2494, by decide⟩,⟨2495, by decide⟩]
def part4 : List (Fin 77381) := [⟨2496, by decide⟩,⟨2497, by decide⟩,⟨2498, by decide⟩,⟨2499, by decide⟩,⟨2500, by decide⟩,⟨2501, by decide⟩,⟨2502, by decide⟩,⟨2503, by decide⟩,⟨2504, by decide⟩,⟨2505, by decide⟩,⟨2506, by decide⟩,⟨2507, by decide⟩,⟨2508, by decide⟩,⟨2509, by decide⟩,⟨2510, by decide⟩,⟨2511, by decide⟩]
def part5 : List (Fin 77381) := [⟨2512, by decide⟩,⟨2513, by decide⟩,⟨2514, by decide⟩,⟨2515, by decide⟩,⟨2516, by decide⟩,⟨2517, by decide⟩,⟨2518, by decide⟩,⟨2519, by decide⟩,⟨2520, by decide⟩,⟨2521, by decide⟩,⟨2522, by decide⟩,⟨2523, by decide⟩,⟨2524, by decide⟩,⟨2525, by decide⟩,⟨2526, by decide⟩,⟨2527, by decide⟩]
def part6 : List (Fin 77381) := [⟨2528, by decide⟩,⟨2529, by decide⟩,⟨2530, by decide⟩,⟨2531, by decide⟩,⟨2532, by decide⟩,⟨2533, by decide⟩,⟨2534, by decide⟩,⟨2535, by decide⟩,⟨2536, by decide⟩,⟨2537, by decide⟩,⟨2538, by decide⟩,⟨2539, by decide⟩,⟨2540, by decide⟩,⟨2541, by decide⟩,⟨2542, by decide⟩,⟨2543, by decide⟩]
def part7 : List (Fin 77381) := [⟨2544, by decide⟩,⟨2545, by decide⟩,⟨2546, by decide⟩,⟨2547, by decide⟩,⟨2548, by decide⟩,⟨2549, by decide⟩,⟨2550, by decide⟩,⟨2551, by decide⟩,⟨2552, by decide⟩,⟨2553, by decide⟩,⟨2554, by decide⟩,⟨2555, by decide⟩,⟨2556, by decide⟩,⟨2557, by decide⟩,⟨2558, by decide⟩,⟨2559, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨9, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨9, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P09H1
