import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P13H0`: IDs 3328 … 3455

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 13 0`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P13H0
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3328, by decide⟩,⟨3329, by decide⟩,⟨3330, by decide⟩,⟨3331, by decide⟩,⟨3332, by decide⟩,⟨3333, by decide⟩,⟨3334, by decide⟩,⟨3335, by decide⟩,⟨3336, by decide⟩,⟨3337, by decide⟩,⟨3338, by decide⟩,⟨3339, by decide⟩,⟨3340, by decide⟩,⟨3341, by decide⟩,⟨3342, by decide⟩,⟨3343, by decide⟩]
def part1 : List (Fin 77381) := [⟨3344, by decide⟩,⟨3345, by decide⟩,⟨3346, by decide⟩,⟨3347, by decide⟩,⟨3348, by decide⟩,⟨3349, by decide⟩,⟨3350, by decide⟩,⟨3351, by decide⟩,⟨3352, by decide⟩,⟨3353, by decide⟩,⟨3354, by decide⟩,⟨3355, by decide⟩,⟨3356, by decide⟩,⟨3357, by decide⟩,⟨3358, by decide⟩,⟨3359, by decide⟩]
def part2 : List (Fin 77381) := [⟨3360, by decide⟩,⟨3361, by decide⟩,⟨3362, by decide⟩,⟨3363, by decide⟩,⟨3364, by decide⟩,⟨3365, by decide⟩,⟨3366, by decide⟩,⟨3367, by decide⟩,⟨3368, by decide⟩,⟨3369, by decide⟩,⟨3370, by decide⟩,⟨3371, by decide⟩,⟨3372, by decide⟩,⟨3373, by decide⟩,⟨3374, by decide⟩,⟨3375, by decide⟩]
def part3 : List (Fin 77381) := [⟨3376, by decide⟩,⟨3377, by decide⟩,⟨3378, by decide⟩,⟨3379, by decide⟩,⟨3380, by decide⟩,⟨3381, by decide⟩,⟨3382, by decide⟩,⟨3383, by decide⟩,⟨3384, by decide⟩,⟨3385, by decide⟩,⟨3386, by decide⟩,⟨3387, by decide⟩,⟨3388, by decide⟩,⟨3389, by decide⟩,⟨3390, by decide⟩,⟨3391, by decide⟩]
def part4 : List (Fin 77381) := [⟨3392, by decide⟩,⟨3393, by decide⟩,⟨3394, by decide⟩,⟨3395, by decide⟩,⟨3396, by decide⟩,⟨3397, by decide⟩,⟨3398, by decide⟩,⟨3399, by decide⟩,⟨3400, by decide⟩,⟨3401, by decide⟩,⟨3402, by decide⟩,⟨3403, by decide⟩,⟨3404, by decide⟩,⟨3405, by decide⟩,⟨3406, by decide⟩,⟨3407, by decide⟩]
def part5 : List (Fin 77381) := [⟨3408, by decide⟩,⟨3409, by decide⟩,⟨3410, by decide⟩,⟨3411, by decide⟩,⟨3412, by decide⟩,⟨3413, by decide⟩,⟨3414, by decide⟩,⟨3415, by decide⟩,⟨3416, by decide⟩,⟨3417, by decide⟩,⟨3418, by decide⟩,⟨3419, by decide⟩,⟨3420, by decide⟩,⟨3421, by decide⟩,⟨3422, by decide⟩,⟨3423, by decide⟩]
def part6 : List (Fin 77381) := [⟨3424, by decide⟩,⟨3425, by decide⟩,⟨3426, by decide⟩,⟨3427, by decide⟩,⟨3428, by decide⟩,⟨3429, by decide⟩,⟨3430, by decide⟩,⟨3431, by decide⟩,⟨3432, by decide⟩,⟨3433, by decide⟩,⟨3434, by decide⟩,⟨3435, by decide⟩,⟨3436, by decide⟩,⟨3437, by decide⟩,⟨3438, by decide⟩,⟨3439, by decide⟩]
def part7 : List (Fin 77381) := [⟨3440, by decide⟩,⟨3441, by decide⟩,⟨3442, by decide⟩,⟨3443, by decide⟩,⟨3444, by decide⟩,⟨3445, by decide⟩,⟨3446, by decide⟩,⟨3447, by decide⟩,⟨3448, by decide⟩,⟨3449, by decide⟩,⟨3450, by decide⟩,⟨3451, by decide⟩,⟨3452, by decide⟩,⟨3453, by decide⟩,⟨3454, by decide⟩,⟨3455, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨13, by decide⟩ ⟨0, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨13, by decide⟩ ⟨0, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P13H0
