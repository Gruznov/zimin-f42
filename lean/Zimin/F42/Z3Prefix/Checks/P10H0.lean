import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P10H0`: IDs 2560 … 2687

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 10 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P10H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2560, by decide⟩,⟨2561, by decide⟩,⟨2562, by decide⟩,⟨2563, by decide⟩,⟨2564, by decide⟩,⟨2565, by decide⟩,⟨2566, by decide⟩,⟨2567, by decide⟩,⟨2568, by decide⟩,⟨2569, by decide⟩,⟨2570, by decide⟩,⟨2571, by decide⟩,⟨2572, by decide⟩,⟨2573, by decide⟩,⟨2574, by decide⟩,⟨2575, by decide⟩]
def part1 : List (Fin 77381) := [⟨2576, by decide⟩,⟨2577, by decide⟩,⟨2578, by decide⟩,⟨2579, by decide⟩,⟨2580, by decide⟩,⟨2581, by decide⟩,⟨2582, by decide⟩,⟨2583, by decide⟩,⟨2584, by decide⟩,⟨2585, by decide⟩,⟨2586, by decide⟩,⟨2587, by decide⟩,⟨2588, by decide⟩,⟨2589, by decide⟩,⟨2590, by decide⟩,⟨2591, by decide⟩]
def part2 : List (Fin 77381) := [⟨2592, by decide⟩,⟨2593, by decide⟩,⟨2594, by decide⟩,⟨2595, by decide⟩,⟨2596, by decide⟩,⟨2597, by decide⟩,⟨2598, by decide⟩,⟨2599, by decide⟩,⟨2600, by decide⟩,⟨2601, by decide⟩,⟨2602, by decide⟩,⟨2603, by decide⟩,⟨2604, by decide⟩,⟨2605, by decide⟩,⟨2606, by decide⟩,⟨2607, by decide⟩]
def part3 : List (Fin 77381) := [⟨2608, by decide⟩,⟨2609, by decide⟩,⟨2610, by decide⟩,⟨2611, by decide⟩,⟨2612, by decide⟩,⟨2613, by decide⟩,⟨2614, by decide⟩,⟨2615, by decide⟩,⟨2616, by decide⟩,⟨2617, by decide⟩,⟨2618, by decide⟩,⟨2619, by decide⟩,⟨2620, by decide⟩,⟨2621, by decide⟩,⟨2622, by decide⟩,⟨2623, by decide⟩]
def part4 : List (Fin 77381) := [⟨2624, by decide⟩,⟨2625, by decide⟩,⟨2626, by decide⟩,⟨2627, by decide⟩,⟨2628, by decide⟩,⟨2629, by decide⟩,⟨2630, by decide⟩,⟨2631, by decide⟩,⟨2632, by decide⟩,⟨2633, by decide⟩,⟨2634, by decide⟩,⟨2635, by decide⟩,⟨2636, by decide⟩,⟨2637, by decide⟩,⟨2638, by decide⟩,⟨2639, by decide⟩]
def part5 : List (Fin 77381) := [⟨2640, by decide⟩,⟨2641, by decide⟩,⟨2642, by decide⟩,⟨2643, by decide⟩,⟨2644, by decide⟩,⟨2645, by decide⟩,⟨2646, by decide⟩,⟨2647, by decide⟩,⟨2648, by decide⟩,⟨2649, by decide⟩,⟨2650, by decide⟩,⟨2651, by decide⟩,⟨2652, by decide⟩,⟨2653, by decide⟩,⟨2654, by decide⟩,⟨2655, by decide⟩]
def part6 : List (Fin 77381) := [⟨2656, by decide⟩,⟨2657, by decide⟩,⟨2658, by decide⟩,⟨2659, by decide⟩,⟨2660, by decide⟩,⟨2661, by decide⟩,⟨2662, by decide⟩,⟨2663, by decide⟩,⟨2664, by decide⟩,⟨2665, by decide⟩,⟨2666, by decide⟩,⟨2667, by decide⟩,⟨2668, by decide⟩,⟨2669, by decide⟩,⟨2670, by decide⟩,⟨2671, by decide⟩]
def part7 : List (Fin 77381) := [⟨2672, by decide⟩,⟨2673, by decide⟩,⟨2674, by decide⟩,⟨2675, by decide⟩,⟨2676, by decide⟩,⟨2677, by decide⟩,⟨2678, by decide⟩,⟨2679, by decide⟩,⟨2680, by decide⟩,⟨2681, by decide⟩,⟨2682, by decide⟩,⟨2683, by decide⟩,⟨2684, by decide⟩,⟨2685, by decide⟩,⟨2686, by decide⟩,⟨2687, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨10, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨10, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P10H0
