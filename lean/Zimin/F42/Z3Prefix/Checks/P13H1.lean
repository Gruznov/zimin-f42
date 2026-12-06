import Zimin.F42.Z3Prefix.Table

/-!
# Z3Prefix — node checks of half `P13H1`: IDs 3456 … 3583

`half_checked` is `nodeChecks` on the partial table `rowsP`/`tailsP` over
`halfIds 13 1`, proved in 8 explicit parts of 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix.Checks.P13H1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3456, by decide⟩,⟨3457, by decide⟩,⟨3458, by decide⟩,⟨3459, by decide⟩,⟨3460, by decide⟩,⟨3461, by decide⟩,⟨3462, by decide⟩,⟨3463, by decide⟩,⟨3464, by decide⟩,⟨3465, by decide⟩,⟨3466, by decide⟩,⟨3467, by decide⟩,⟨3468, by decide⟩,⟨3469, by decide⟩,⟨3470, by decide⟩,⟨3471, by decide⟩]
def part1 : List (Fin 77381) := [⟨3472, by decide⟩,⟨3473, by decide⟩,⟨3474, by decide⟩,⟨3475, by decide⟩,⟨3476, by decide⟩,⟨3477, by decide⟩,⟨3478, by decide⟩,⟨3479, by decide⟩,⟨3480, by decide⟩,⟨3481, by decide⟩,⟨3482, by decide⟩,⟨3483, by decide⟩,⟨3484, by decide⟩,⟨3485, by decide⟩,⟨3486, by decide⟩,⟨3487, by decide⟩]
def part2 : List (Fin 77381) := [⟨3488, by decide⟩,⟨3489, by decide⟩,⟨3490, by decide⟩,⟨3491, by decide⟩,⟨3492, by decide⟩,⟨3493, by decide⟩,⟨3494, by decide⟩,⟨3495, by decide⟩,⟨3496, by decide⟩,⟨3497, by decide⟩,⟨3498, by decide⟩,⟨3499, by decide⟩,⟨3500, by decide⟩,⟨3501, by decide⟩,⟨3502, by decide⟩,⟨3503, by decide⟩]
def part3 : List (Fin 77381) := [⟨3504, by decide⟩,⟨3505, by decide⟩,⟨3506, by decide⟩,⟨3507, by decide⟩,⟨3508, by decide⟩,⟨3509, by decide⟩,⟨3510, by decide⟩,⟨3511, by decide⟩,⟨3512, by decide⟩,⟨3513, by decide⟩,⟨3514, by decide⟩,⟨3515, by decide⟩,⟨3516, by decide⟩,⟨3517, by decide⟩,⟨3518, by decide⟩,⟨3519, by decide⟩]
def part4 : List (Fin 77381) := [⟨3520, by decide⟩,⟨3521, by decide⟩,⟨3522, by decide⟩,⟨3523, by decide⟩,⟨3524, by decide⟩,⟨3525, by decide⟩,⟨3526, by decide⟩,⟨3527, by decide⟩,⟨3528, by decide⟩,⟨3529, by decide⟩,⟨3530, by decide⟩,⟨3531, by decide⟩,⟨3532, by decide⟩,⟨3533, by decide⟩,⟨3534, by decide⟩,⟨3535, by decide⟩]
def part5 : List (Fin 77381) := [⟨3536, by decide⟩,⟨3537, by decide⟩,⟨3538, by decide⟩,⟨3539, by decide⟩,⟨3540, by decide⟩,⟨3541, by decide⟩,⟨3542, by decide⟩,⟨3543, by decide⟩,⟨3544, by decide⟩,⟨3545, by decide⟩,⟨3546, by decide⟩,⟨3547, by decide⟩,⟨3548, by decide⟩,⟨3549, by decide⟩,⟨3550, by decide⟩,⟨3551, by decide⟩]
def part6 : List (Fin 77381) := [⟨3552, by decide⟩,⟨3553, by decide⟩,⟨3554, by decide⟩,⟨3555, by decide⟩,⟨3556, by decide⟩,⟨3557, by decide⟩,⟨3558, by decide⟩,⟨3559, by decide⟩,⟨3560, by decide⟩,⟨3561, by decide⟩,⟨3562, by decide⟩,⟨3563, by decide⟩,⟨3564, by decide⟩,⟨3565, by decide⟩,⟨3566, by decide⟩,⟨3567, by decide⟩]
def part7 : List (Fin 77381) := [⟨3568, by decide⟩,⟨3569, by decide⟩,⟨3570, by decide⟩,⟨3571, by decide⟩,⟨3572, by decide⟩,⟨3573, by decide⟩,⟨3574, by decide⟩,⟨3575, by decide⟩,⟨3576, by decide⟩,⟨3577, by decide⟩,⟨3578, by decide⟩,⟨3579, by decide⟩,⟨3580, by decide⟩,⟨3581, by decide⟩,⟨3582, by decide⟩,⟨3583, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = halfIds ⟨13, by decide⟩ ⟨1, by decide⟩ := by decide
theorem part0_checked : nodeChecks rowsP tailsP part0 = true := by decide
theorem part1_checked : nodeChecks rowsP tailsP part1 = true := by decide
theorem part2_checked : nodeChecks rowsP tailsP part2 = true := by decide
theorem part3_checked : nodeChecks rowsP tailsP part3 = true := by decide
theorem part4_checked : nodeChecks rowsP tailsP part4 = true := by decide
theorem part5_checked : nodeChecks rowsP tailsP part5 = true := by decide
theorem part6_checked : nodeChecks rowsP tailsP part6 = true := by decide
theorem part7_checked : nodeChecks rowsP tailsP part7 = true := by decide
theorem half_checked : nodeChecks rowsP tailsP (halfIds ⟨13, by decide⟩ ⟨1, by decide⟩) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsP tailsP part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsP tailsP part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsP tailsP part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsP tailsP part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsP tailsP part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsP tailsP part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsP tailsP part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsP tailsP part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsP tailsP [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Prefix.Checks.P13H1
