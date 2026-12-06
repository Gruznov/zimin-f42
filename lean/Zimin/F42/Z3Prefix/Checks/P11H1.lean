import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P11H1`: IDs 2944 … 3071

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 11 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P11H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨2944, by decide⟩,⟨2945, by decide⟩,⟨2946, by decide⟩,⟨2947, by decide⟩,⟨2948, by decide⟩,⟨2949, by decide⟩,⟨2950, by decide⟩,⟨2951, by decide⟩,⟨2952, by decide⟩,⟨2953, by decide⟩,⟨2954, by decide⟩,⟨2955, by decide⟩,⟨2956, by decide⟩,⟨2957, by decide⟩,⟨2958, by decide⟩,⟨2959, by decide⟩]
def part1 : List (Fin 77381) := [⟨2960, by decide⟩,⟨2961, by decide⟩,⟨2962, by decide⟩,⟨2963, by decide⟩,⟨2964, by decide⟩,⟨2965, by decide⟩,⟨2966, by decide⟩,⟨2967, by decide⟩,⟨2968, by decide⟩,⟨2969, by decide⟩,⟨2970, by decide⟩,⟨2971, by decide⟩,⟨2972, by decide⟩,⟨2973, by decide⟩,⟨2974, by decide⟩,⟨2975, by decide⟩]
def part2 : List (Fin 77381) := [⟨2976, by decide⟩,⟨2977, by decide⟩,⟨2978, by decide⟩,⟨2979, by decide⟩,⟨2980, by decide⟩,⟨2981, by decide⟩,⟨2982, by decide⟩,⟨2983, by decide⟩,⟨2984, by decide⟩,⟨2985, by decide⟩,⟨2986, by decide⟩,⟨2987, by decide⟩,⟨2988, by decide⟩,⟨2989, by decide⟩,⟨2990, by decide⟩,⟨2991, by decide⟩]
def part3 : List (Fin 77381) := [⟨2992, by decide⟩,⟨2993, by decide⟩,⟨2994, by decide⟩,⟨2995, by decide⟩,⟨2996, by decide⟩,⟨2997, by decide⟩,⟨2998, by decide⟩,⟨2999, by decide⟩,⟨3000, by decide⟩,⟨3001, by decide⟩,⟨3002, by decide⟩,⟨3003, by decide⟩,⟨3004, by decide⟩,⟨3005, by decide⟩,⟨3006, by decide⟩,⟨3007, by decide⟩]
def part4 : List (Fin 77381) := [⟨3008, by decide⟩,⟨3009, by decide⟩,⟨3010, by decide⟩,⟨3011, by decide⟩,⟨3012, by decide⟩,⟨3013, by decide⟩,⟨3014, by decide⟩,⟨3015, by decide⟩,⟨3016, by decide⟩,⟨3017, by decide⟩,⟨3018, by decide⟩,⟨3019, by decide⟩,⟨3020, by decide⟩,⟨3021, by decide⟩,⟨3022, by decide⟩,⟨3023, by decide⟩]
def part5 : List (Fin 77381) := [⟨3024, by decide⟩,⟨3025, by decide⟩,⟨3026, by decide⟩,⟨3027, by decide⟩,⟨3028, by decide⟩,⟨3029, by decide⟩,⟨3030, by decide⟩,⟨3031, by decide⟩,⟨3032, by decide⟩,⟨3033, by decide⟩,⟨3034, by decide⟩,⟨3035, by decide⟩,⟨3036, by decide⟩,⟨3037, by decide⟩,⟨3038, by decide⟩,⟨3039, by decide⟩]
def part6 : List (Fin 77381) := [⟨3040, by decide⟩,⟨3041, by decide⟩,⟨3042, by decide⟩,⟨3043, by decide⟩,⟨3044, by decide⟩,⟨3045, by decide⟩,⟨3046, by decide⟩,⟨3047, by decide⟩,⟨3048, by decide⟩,⟨3049, by decide⟩,⟨3050, by decide⟩,⟨3051, by decide⟩,⟨3052, by decide⟩,⟨3053, by decide⟩,⟨3054, by decide⟩,⟨3055, by decide⟩]
def part7 : List (Fin 77381) := [⟨3056, by decide⟩,⟨3057, by decide⟩,⟨3058, by decide⟩,⟨3059, by decide⟩,⟨3060, by decide⟩,⟨3061, by decide⟩,⟨3062, by decide⟩,⟨3063, by decide⟩,⟨3064, by decide⟩,⟨3065, by decide⟩,⟨3066, by decide⟩,⟨3067, by decide⟩,⟨3068, by decide⟩,⟨3069, by decide⟩,⟨3070, by decide⟩,⟨3071, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨11, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨11, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P11H1
