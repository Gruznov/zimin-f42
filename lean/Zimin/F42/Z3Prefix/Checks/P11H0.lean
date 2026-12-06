import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P11H0`: IDs 2816 … 2943

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 11 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P11H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2816, by decide⟩,⟨2817, by decide⟩,⟨2818, by decide⟩,⟨2819, by decide⟩,⟨2820, by decide⟩,⟨2821, by decide⟩,⟨2822, by decide⟩,⟨2823, by decide⟩,⟨2824, by decide⟩,⟨2825, by decide⟩,⟨2826, by decide⟩,⟨2827, by decide⟩,⟨2828, by decide⟩,⟨2829, by decide⟩,⟨2830, by decide⟩,⟨2831, by decide⟩]
def part1 : List (Fin 77381) := [⟨2832, by decide⟩,⟨2833, by decide⟩,⟨2834, by decide⟩,⟨2835, by decide⟩,⟨2836, by decide⟩,⟨2837, by decide⟩,⟨2838, by decide⟩,⟨2839, by decide⟩,⟨2840, by decide⟩,⟨2841, by decide⟩,⟨2842, by decide⟩,⟨2843, by decide⟩,⟨2844, by decide⟩,⟨2845, by decide⟩,⟨2846, by decide⟩,⟨2847, by decide⟩]
def part2 : List (Fin 77381) := [⟨2848, by decide⟩,⟨2849, by decide⟩,⟨2850, by decide⟩,⟨2851, by decide⟩,⟨2852, by decide⟩,⟨2853, by decide⟩,⟨2854, by decide⟩,⟨2855, by decide⟩,⟨2856, by decide⟩,⟨2857, by decide⟩,⟨2858, by decide⟩,⟨2859, by decide⟩,⟨2860, by decide⟩,⟨2861, by decide⟩,⟨2862, by decide⟩,⟨2863, by decide⟩]
def part3 : List (Fin 77381) := [⟨2864, by decide⟩,⟨2865, by decide⟩,⟨2866, by decide⟩,⟨2867, by decide⟩,⟨2868, by decide⟩,⟨2869, by decide⟩,⟨2870, by decide⟩,⟨2871, by decide⟩,⟨2872, by decide⟩,⟨2873, by decide⟩,⟨2874, by decide⟩,⟨2875, by decide⟩,⟨2876, by decide⟩,⟨2877, by decide⟩,⟨2878, by decide⟩,⟨2879, by decide⟩]
def part4 : List (Fin 77381) := [⟨2880, by decide⟩,⟨2881, by decide⟩,⟨2882, by decide⟩,⟨2883, by decide⟩,⟨2884, by decide⟩,⟨2885, by decide⟩,⟨2886, by decide⟩,⟨2887, by decide⟩,⟨2888, by decide⟩,⟨2889, by decide⟩,⟨2890, by decide⟩,⟨2891, by decide⟩,⟨2892, by decide⟩,⟨2893, by decide⟩,⟨2894, by decide⟩,⟨2895, by decide⟩]
def part5 : List (Fin 77381) := [⟨2896, by decide⟩,⟨2897, by decide⟩,⟨2898, by decide⟩,⟨2899, by decide⟩,⟨2900, by decide⟩,⟨2901, by decide⟩,⟨2902, by decide⟩,⟨2903, by decide⟩,⟨2904, by decide⟩,⟨2905, by decide⟩,⟨2906, by decide⟩,⟨2907, by decide⟩,⟨2908, by decide⟩,⟨2909, by decide⟩,⟨2910, by decide⟩,⟨2911, by decide⟩]
def part6 : List (Fin 77381) := [⟨2912, by decide⟩,⟨2913, by decide⟩,⟨2914, by decide⟩,⟨2915, by decide⟩,⟨2916, by decide⟩,⟨2917, by decide⟩,⟨2918, by decide⟩,⟨2919, by decide⟩,⟨2920, by decide⟩,⟨2921, by decide⟩,⟨2922, by decide⟩,⟨2923, by decide⟩,⟨2924, by decide⟩,⟨2925, by decide⟩,⟨2926, by decide⟩,⟨2927, by decide⟩]
def part7 : List (Fin 77381) := [⟨2928, by decide⟩,⟨2929, by decide⟩,⟨2930, by decide⟩,⟨2931, by decide⟩,⟨2932, by decide⟩,⟨2933, by decide⟩,⟨2934, by decide⟩,⟨2935, by decide⟩,⟨2936, by decide⟩,⟨2937, by decide⟩,⟨2938, by decide⟩,⟨2939, by decide⟩,⟨2940, by decide⟩,⟨2941, by decide⟩,⟨2942, by decide⟩,⟨2943, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨11, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨11, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P11H0
