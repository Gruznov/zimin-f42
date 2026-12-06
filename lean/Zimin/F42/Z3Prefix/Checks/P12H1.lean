import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P12H1`: IDs 3200 … 3327

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 12 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P12H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3200, by decide⟩,⟨3201, by decide⟩,⟨3202, by decide⟩,⟨3203, by decide⟩,⟨3204, by decide⟩,⟨3205, by decide⟩,⟨3206, by decide⟩,⟨3207, by decide⟩,⟨3208, by decide⟩,⟨3209, by decide⟩,⟨3210, by decide⟩,⟨3211, by decide⟩,⟨3212, by decide⟩,⟨3213, by decide⟩,⟨3214, by decide⟩,⟨3215, by decide⟩]
def part1 : List (Fin 77381) := [⟨3216, by decide⟩,⟨3217, by decide⟩,⟨3218, by decide⟩,⟨3219, by decide⟩,⟨3220, by decide⟩,⟨3221, by decide⟩,⟨3222, by decide⟩,⟨3223, by decide⟩,⟨3224, by decide⟩,⟨3225, by decide⟩,⟨3226, by decide⟩,⟨3227, by decide⟩,⟨3228, by decide⟩,⟨3229, by decide⟩,⟨3230, by decide⟩,⟨3231, by decide⟩]
def part2 : List (Fin 77381) := [⟨3232, by decide⟩,⟨3233, by decide⟩,⟨3234, by decide⟩,⟨3235, by decide⟩,⟨3236, by decide⟩,⟨3237, by decide⟩,⟨3238, by decide⟩,⟨3239, by decide⟩,⟨3240, by decide⟩,⟨3241, by decide⟩,⟨3242, by decide⟩,⟨3243, by decide⟩,⟨3244, by decide⟩,⟨3245, by decide⟩,⟨3246, by decide⟩,⟨3247, by decide⟩]
def part3 : List (Fin 77381) := [⟨3248, by decide⟩,⟨3249, by decide⟩,⟨3250, by decide⟩,⟨3251, by decide⟩,⟨3252, by decide⟩,⟨3253, by decide⟩,⟨3254, by decide⟩,⟨3255, by decide⟩,⟨3256, by decide⟩,⟨3257, by decide⟩,⟨3258, by decide⟩,⟨3259, by decide⟩,⟨3260, by decide⟩,⟨3261, by decide⟩,⟨3262, by decide⟩,⟨3263, by decide⟩]
def part4 : List (Fin 77381) := [⟨3264, by decide⟩,⟨3265, by decide⟩,⟨3266, by decide⟩,⟨3267, by decide⟩,⟨3268, by decide⟩,⟨3269, by decide⟩,⟨3270, by decide⟩,⟨3271, by decide⟩,⟨3272, by decide⟩,⟨3273, by decide⟩,⟨3274, by decide⟩,⟨3275, by decide⟩,⟨3276, by decide⟩,⟨3277, by decide⟩,⟨3278, by decide⟩,⟨3279, by decide⟩]
def part5 : List (Fin 77381) := [⟨3280, by decide⟩,⟨3281, by decide⟩,⟨3282, by decide⟩,⟨3283, by decide⟩,⟨3284, by decide⟩,⟨3285, by decide⟩,⟨3286, by decide⟩,⟨3287, by decide⟩,⟨3288, by decide⟩,⟨3289, by decide⟩,⟨3290, by decide⟩,⟨3291, by decide⟩,⟨3292, by decide⟩,⟨3293, by decide⟩,⟨3294, by decide⟩,⟨3295, by decide⟩]
def part6 : List (Fin 77381) := [⟨3296, by decide⟩,⟨3297, by decide⟩,⟨3298, by decide⟩,⟨3299, by decide⟩,⟨3300, by decide⟩,⟨3301, by decide⟩,⟨3302, by decide⟩,⟨3303, by decide⟩,⟨3304, by decide⟩,⟨3305, by decide⟩,⟨3306, by decide⟩,⟨3307, by decide⟩,⟨3308, by decide⟩,⟨3309, by decide⟩,⟨3310, by decide⟩,⟨3311, by decide⟩]
def part7 : List (Fin 77381) := [⟨3312, by decide⟩,⟨3313, by decide⟩,⟨3314, by decide⟩,⟨3315, by decide⟩,⟨3316, by decide⟩,⟨3317, by decide⟩,⟨3318, by decide⟩,⟨3319, by decide⟩,⟨3320, by decide⟩,⟨3321, by decide⟩,⟨3322, by decide⟩,⟨3323, by decide⟩,⟨3324, by decide⟩,⟨3325, by decide⟩,⟨3326, by decide⟩,⟨3327, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨12, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨12, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P12H1
