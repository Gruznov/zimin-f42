import Zimin.F42.Z3Upto12.Table12

/-!
# Z3Upto12 — node checks `N1`: IDs 3712 … 3839

`chunk_checked` is `nodeChecks` on the extended table `rowsQ`/`tailsQ` over
`blockIds 3712 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.N1
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3712, by decide⟩,⟨3713, by decide⟩,⟨3714, by decide⟩,⟨3715, by decide⟩,⟨3716, by decide⟩,⟨3717, by decide⟩,⟨3718, by decide⟩,⟨3719, by decide⟩,⟨3720, by decide⟩,⟨3721, by decide⟩,⟨3722, by decide⟩,⟨3723, by decide⟩,⟨3724, by decide⟩,⟨3725, by decide⟩,⟨3726, by decide⟩,⟨3727, by decide⟩]
def part1 : List (Fin 77381) := [⟨3728, by decide⟩,⟨3729, by decide⟩,⟨3730, by decide⟩,⟨3731, by decide⟩,⟨3732, by decide⟩,⟨3733, by decide⟩,⟨3734, by decide⟩,⟨3735, by decide⟩,⟨3736, by decide⟩,⟨3737, by decide⟩,⟨3738, by decide⟩,⟨3739, by decide⟩,⟨3740, by decide⟩,⟨3741, by decide⟩,⟨3742, by decide⟩,⟨3743, by decide⟩]
def part2 : List (Fin 77381) := [⟨3744, by decide⟩,⟨3745, by decide⟩,⟨3746, by decide⟩,⟨3747, by decide⟩,⟨3748, by decide⟩,⟨3749, by decide⟩,⟨3750, by decide⟩,⟨3751, by decide⟩,⟨3752, by decide⟩,⟨3753, by decide⟩,⟨3754, by decide⟩,⟨3755, by decide⟩,⟨3756, by decide⟩,⟨3757, by decide⟩,⟨3758, by decide⟩,⟨3759, by decide⟩]
def part3 : List (Fin 77381) := [⟨3760, by decide⟩,⟨3761, by decide⟩,⟨3762, by decide⟩,⟨3763, by decide⟩,⟨3764, by decide⟩,⟨3765, by decide⟩,⟨3766, by decide⟩,⟨3767, by decide⟩,⟨3768, by decide⟩,⟨3769, by decide⟩,⟨3770, by decide⟩,⟨3771, by decide⟩,⟨3772, by decide⟩,⟨3773, by decide⟩,⟨3774, by decide⟩,⟨3775, by decide⟩]
def part4 : List (Fin 77381) := [⟨3776, by decide⟩,⟨3777, by decide⟩,⟨3778, by decide⟩,⟨3779, by decide⟩,⟨3780, by decide⟩,⟨3781, by decide⟩,⟨3782, by decide⟩,⟨3783, by decide⟩,⟨3784, by decide⟩,⟨3785, by decide⟩,⟨3786, by decide⟩,⟨3787, by decide⟩,⟨3788, by decide⟩,⟨3789, by decide⟩,⟨3790, by decide⟩,⟨3791, by decide⟩]
def part5 : List (Fin 77381) := [⟨3792, by decide⟩,⟨3793, by decide⟩,⟨3794, by decide⟩,⟨3795, by decide⟩,⟨3796, by decide⟩,⟨3797, by decide⟩,⟨3798, by decide⟩,⟨3799, by decide⟩,⟨3800, by decide⟩,⟨3801, by decide⟩,⟨3802, by decide⟩,⟨3803, by decide⟩,⟨3804, by decide⟩,⟨3805, by decide⟩,⟨3806, by decide⟩,⟨3807, by decide⟩]
def part6 : List (Fin 77381) := [⟨3808, by decide⟩,⟨3809, by decide⟩,⟨3810, by decide⟩,⟨3811, by decide⟩,⟨3812, by decide⟩,⟨3813, by decide⟩,⟨3814, by decide⟩,⟨3815, by decide⟩,⟨3816, by decide⟩,⟨3817, by decide⟩,⟨3818, by decide⟩,⟨3819, by decide⟩,⟨3820, by decide⟩,⟨3821, by decide⟩,⟨3822, by decide⟩,⟨3823, by decide⟩]
def part7 : List (Fin 77381) := [⟨3824, by decide⟩,⟨3825, by decide⟩,⟨3826, by decide⟩,⟨3827, by decide⟩,⟨3828, by decide⟩,⟨3829, by decide⟩,⟨3830, by decide⟩,⟨3831, by decide⟩,⟨3832, by decide⟩,⟨3833, by decide⟩,⟨3834, by decide⟩,⟨3835, by decide⟩,⟨3836, by decide⟩,⟨3837, by decide⟩,⟨3838, by decide⟩,⟨3839, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 3712 128 := by decide
theorem part0_checked : nodeChecks rowsQ tailsQ part0 = true := by decide
theorem part1_checked : nodeChecks rowsQ tailsQ part1 = true := by decide
theorem part2_checked : nodeChecks rowsQ tailsQ part2 = true := by decide
theorem part3_checked : nodeChecks rowsQ tailsQ part3 = true := by decide
theorem part4_checked : nodeChecks rowsQ tailsQ part4 = true := by decide
theorem part5_checked : nodeChecks rowsQ tailsQ part5 = true := by decide
theorem part6_checked : nodeChecks rowsQ tailsQ part6 = true := by decide
theorem part7_checked : nodeChecks rowsQ tailsQ part7 = true := by decide
theorem chunk_checked : nodeChecks rowsQ tailsQ (blockIds 3712 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsQ tailsQ part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsQ tailsQ part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsQ tailsQ part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsQ tailsQ part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsQ tailsQ part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsQ tailsQ part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsQ tailsQ part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsQ tailsQ part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsQ tailsQ [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.N1
