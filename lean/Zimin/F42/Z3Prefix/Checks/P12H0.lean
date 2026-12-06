import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P12H0`: IDs 3072 … 3199

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 12 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P12H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3072, by decide⟩,⟨3073, by decide⟩,⟨3074, by decide⟩,⟨3075, by decide⟩,⟨3076, by decide⟩,⟨3077, by decide⟩,⟨3078, by decide⟩,⟨3079, by decide⟩,⟨3080, by decide⟩,⟨3081, by decide⟩,⟨3082, by decide⟩,⟨3083, by decide⟩,⟨3084, by decide⟩,⟨3085, by decide⟩,⟨3086, by decide⟩,⟨3087, by decide⟩]
def part1 : List (Fin 77381) := [⟨3088, by decide⟩,⟨3089, by decide⟩,⟨3090, by decide⟩,⟨3091, by decide⟩,⟨3092, by decide⟩,⟨3093, by decide⟩,⟨3094, by decide⟩,⟨3095, by decide⟩,⟨3096, by decide⟩,⟨3097, by decide⟩,⟨3098, by decide⟩,⟨3099, by decide⟩,⟨3100, by decide⟩,⟨3101, by decide⟩,⟨3102, by decide⟩,⟨3103, by decide⟩]
def part2 : List (Fin 77381) := [⟨3104, by decide⟩,⟨3105, by decide⟩,⟨3106, by decide⟩,⟨3107, by decide⟩,⟨3108, by decide⟩,⟨3109, by decide⟩,⟨3110, by decide⟩,⟨3111, by decide⟩,⟨3112, by decide⟩,⟨3113, by decide⟩,⟨3114, by decide⟩,⟨3115, by decide⟩,⟨3116, by decide⟩,⟨3117, by decide⟩,⟨3118, by decide⟩,⟨3119, by decide⟩]
def part3 : List (Fin 77381) := [⟨3120, by decide⟩,⟨3121, by decide⟩,⟨3122, by decide⟩,⟨3123, by decide⟩,⟨3124, by decide⟩,⟨3125, by decide⟩,⟨3126, by decide⟩,⟨3127, by decide⟩,⟨3128, by decide⟩,⟨3129, by decide⟩,⟨3130, by decide⟩,⟨3131, by decide⟩,⟨3132, by decide⟩,⟨3133, by decide⟩,⟨3134, by decide⟩,⟨3135, by decide⟩]
def part4 : List (Fin 77381) := [⟨3136, by decide⟩,⟨3137, by decide⟩,⟨3138, by decide⟩,⟨3139, by decide⟩,⟨3140, by decide⟩,⟨3141, by decide⟩,⟨3142, by decide⟩,⟨3143, by decide⟩,⟨3144, by decide⟩,⟨3145, by decide⟩,⟨3146, by decide⟩,⟨3147, by decide⟩,⟨3148, by decide⟩,⟨3149, by decide⟩,⟨3150, by decide⟩,⟨3151, by decide⟩]
def part5 : List (Fin 77381) := [⟨3152, by decide⟩,⟨3153, by decide⟩,⟨3154, by decide⟩,⟨3155, by decide⟩,⟨3156, by decide⟩,⟨3157, by decide⟩,⟨3158, by decide⟩,⟨3159, by decide⟩,⟨3160, by decide⟩,⟨3161, by decide⟩,⟨3162, by decide⟩,⟨3163, by decide⟩,⟨3164, by decide⟩,⟨3165, by decide⟩,⟨3166, by decide⟩,⟨3167, by decide⟩]
def part6 : List (Fin 77381) := [⟨3168, by decide⟩,⟨3169, by decide⟩,⟨3170, by decide⟩,⟨3171, by decide⟩,⟨3172, by decide⟩,⟨3173, by decide⟩,⟨3174, by decide⟩,⟨3175, by decide⟩,⟨3176, by decide⟩,⟨3177, by decide⟩,⟨3178, by decide⟩,⟨3179, by decide⟩,⟨3180, by decide⟩,⟨3181, by decide⟩,⟨3182, by decide⟩,⟨3183, by decide⟩]
def part7 : List (Fin 77381) := [⟨3184, by decide⟩,⟨3185, by decide⟩,⟨3186, by decide⟩,⟨3187, by decide⟩,⟨3188, by decide⟩,⟨3189, by decide⟩,⟨3190, by decide⟩,⟨3191, by decide⟩,⟨3192, by decide⟩,⟨3193, by decide⟩,⟨3194, by decide⟩,⟨3195, by decide⟩,⟨3196, by decide⟩,⟨3197, by decide⟩,⟨3198, by decide⟩,⟨3199, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨12, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨12, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P12H0
