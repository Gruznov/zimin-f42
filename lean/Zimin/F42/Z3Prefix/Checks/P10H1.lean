import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P10H1`: IDs 2688 … 2815

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 10 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P10H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2688, by decide⟩,⟨2689, by decide⟩,⟨2690, by decide⟩,⟨2691, by decide⟩,⟨2692, by decide⟩,⟨2693, by decide⟩,⟨2694, by decide⟩,⟨2695, by decide⟩,⟨2696, by decide⟩,⟨2697, by decide⟩,⟨2698, by decide⟩,⟨2699, by decide⟩,⟨2700, by decide⟩,⟨2701, by decide⟩,⟨2702, by decide⟩,⟨2703, by decide⟩]
def part1 : List (Fin 77381) := [⟨2704, by decide⟩,⟨2705, by decide⟩,⟨2706, by decide⟩,⟨2707, by decide⟩,⟨2708, by decide⟩,⟨2709, by decide⟩,⟨2710, by decide⟩,⟨2711, by decide⟩,⟨2712, by decide⟩,⟨2713, by decide⟩,⟨2714, by decide⟩,⟨2715, by decide⟩,⟨2716, by decide⟩,⟨2717, by decide⟩,⟨2718, by decide⟩,⟨2719, by decide⟩]
def part2 : List (Fin 77381) := [⟨2720, by decide⟩,⟨2721, by decide⟩,⟨2722, by decide⟩,⟨2723, by decide⟩,⟨2724, by decide⟩,⟨2725, by decide⟩,⟨2726, by decide⟩,⟨2727, by decide⟩,⟨2728, by decide⟩,⟨2729, by decide⟩,⟨2730, by decide⟩,⟨2731, by decide⟩,⟨2732, by decide⟩,⟨2733, by decide⟩,⟨2734, by decide⟩,⟨2735, by decide⟩]
def part3 : List (Fin 77381) := [⟨2736, by decide⟩,⟨2737, by decide⟩,⟨2738, by decide⟩,⟨2739, by decide⟩,⟨2740, by decide⟩,⟨2741, by decide⟩,⟨2742, by decide⟩,⟨2743, by decide⟩,⟨2744, by decide⟩,⟨2745, by decide⟩,⟨2746, by decide⟩,⟨2747, by decide⟩,⟨2748, by decide⟩,⟨2749, by decide⟩,⟨2750, by decide⟩,⟨2751, by decide⟩]
def part4 : List (Fin 77381) := [⟨2752, by decide⟩,⟨2753, by decide⟩,⟨2754, by decide⟩,⟨2755, by decide⟩,⟨2756, by decide⟩,⟨2757, by decide⟩,⟨2758, by decide⟩,⟨2759, by decide⟩,⟨2760, by decide⟩,⟨2761, by decide⟩,⟨2762, by decide⟩,⟨2763, by decide⟩,⟨2764, by decide⟩,⟨2765, by decide⟩,⟨2766, by decide⟩,⟨2767, by decide⟩]
def part5 : List (Fin 77381) := [⟨2768, by decide⟩,⟨2769, by decide⟩,⟨2770, by decide⟩,⟨2771, by decide⟩,⟨2772, by decide⟩,⟨2773, by decide⟩,⟨2774, by decide⟩,⟨2775, by decide⟩,⟨2776, by decide⟩,⟨2777, by decide⟩,⟨2778, by decide⟩,⟨2779, by decide⟩,⟨2780, by decide⟩,⟨2781, by decide⟩,⟨2782, by decide⟩,⟨2783, by decide⟩]
def part6 : List (Fin 77381) := [⟨2784, by decide⟩,⟨2785, by decide⟩,⟨2786, by decide⟩,⟨2787, by decide⟩,⟨2788, by decide⟩,⟨2789, by decide⟩,⟨2790, by decide⟩,⟨2791, by decide⟩,⟨2792, by decide⟩,⟨2793, by decide⟩,⟨2794, by decide⟩,⟨2795, by decide⟩,⟨2796, by decide⟩,⟨2797, by decide⟩,⟨2798, by decide⟩,⟨2799, by decide⟩]
def part7 : List (Fin 77381) := [⟨2800, by decide⟩,⟨2801, by decide⟩,⟨2802, by decide⟩,⟨2803, by decide⟩,⟨2804, by decide⟩,⟨2805, by decide⟩,⟨2806, by decide⟩,⟨2807, by decide⟩,⟨2808, by decide⟩,⟨2809, by decide⟩,⟨2810, by decide⟩,⟨2811, by decide⟩,⟨2812, by decide⟩,⟨2813, by decide⟩,⟨2814, by decide⟩,⟨2815, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨10, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨10, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P10H1
