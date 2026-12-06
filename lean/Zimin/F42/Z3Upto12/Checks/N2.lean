import Zimin.F42.Z3Upto12.Table12

/-!
# Z3Upto12 — node checks `N2`: IDs 3840 … 3967

`chunk_checked` is `nodeChecks` on the extended table `rowsQ`/`tailsQ` over
`blockIds 3840 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.N2
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3840, by decide⟩,⟨3841, by decide⟩,⟨3842, by decide⟩,⟨3843, by decide⟩,⟨3844, by decide⟩,⟨3845, by decide⟩,⟨3846, by decide⟩,⟨3847, by decide⟩,⟨3848, by decide⟩,⟨3849, by decide⟩,⟨3850, by decide⟩,⟨3851, by decide⟩,⟨3852, by decide⟩,⟨3853, by decide⟩,⟨3854, by decide⟩,⟨3855, by decide⟩]
def part1 : List (Fin 77381) := [⟨3856, by decide⟩,⟨3857, by decide⟩,⟨3858, by decide⟩,⟨3859, by decide⟩,⟨3860, by decide⟩,⟨3861, by decide⟩,⟨3862, by decide⟩,⟨3863, by decide⟩,⟨3864, by decide⟩,⟨3865, by decide⟩,⟨3866, by decide⟩,⟨3867, by decide⟩,⟨3868, by decide⟩,⟨3869, by decide⟩,⟨3870, by decide⟩,⟨3871, by decide⟩]
def part2 : List (Fin 77381) := [⟨3872, by decide⟩,⟨3873, by decide⟩,⟨3874, by decide⟩,⟨3875, by decide⟩,⟨3876, by decide⟩,⟨3877, by decide⟩,⟨3878, by decide⟩,⟨3879, by decide⟩,⟨3880, by decide⟩,⟨3881, by decide⟩,⟨3882, by decide⟩,⟨3883, by decide⟩,⟨3884, by decide⟩,⟨3885, by decide⟩,⟨3886, by decide⟩,⟨3887, by decide⟩]
def part3 : List (Fin 77381) := [⟨3888, by decide⟩,⟨3889, by decide⟩,⟨3890, by decide⟩,⟨3891, by decide⟩,⟨3892, by decide⟩,⟨3893, by decide⟩,⟨3894, by decide⟩,⟨3895, by decide⟩,⟨3896, by decide⟩,⟨3897, by decide⟩,⟨3898, by decide⟩,⟨3899, by decide⟩,⟨3900, by decide⟩,⟨3901, by decide⟩,⟨3902, by decide⟩,⟨3903, by decide⟩]
def part4 : List (Fin 77381) := [⟨3904, by decide⟩,⟨3905, by decide⟩,⟨3906, by decide⟩,⟨3907, by decide⟩,⟨3908, by decide⟩,⟨3909, by decide⟩,⟨3910, by decide⟩,⟨3911, by decide⟩,⟨3912, by decide⟩,⟨3913, by decide⟩,⟨3914, by decide⟩,⟨3915, by decide⟩,⟨3916, by decide⟩,⟨3917, by decide⟩,⟨3918, by decide⟩,⟨3919, by decide⟩]
def part5 : List (Fin 77381) := [⟨3920, by decide⟩,⟨3921, by decide⟩,⟨3922, by decide⟩,⟨3923, by decide⟩,⟨3924, by decide⟩,⟨3925, by decide⟩,⟨3926, by decide⟩,⟨3927, by decide⟩,⟨3928, by decide⟩,⟨3929, by decide⟩,⟨3930, by decide⟩,⟨3931, by decide⟩,⟨3932, by decide⟩,⟨3933, by decide⟩,⟨3934, by decide⟩,⟨3935, by decide⟩]
def part6 : List (Fin 77381) := [⟨3936, by decide⟩,⟨3937, by decide⟩,⟨3938, by decide⟩,⟨3939, by decide⟩,⟨3940, by decide⟩,⟨3941, by decide⟩,⟨3942, by decide⟩,⟨3943, by decide⟩,⟨3944, by decide⟩,⟨3945, by decide⟩,⟨3946, by decide⟩,⟨3947, by decide⟩,⟨3948, by decide⟩,⟨3949, by decide⟩,⟨3950, by decide⟩,⟨3951, by decide⟩]
def part7 : List (Fin 77381) := [⟨3952, by decide⟩,⟨3953, by decide⟩,⟨3954, by decide⟩,⟨3955, by decide⟩,⟨3956, by decide⟩,⟨3957, by decide⟩,⟨3958, by decide⟩,⟨3959, by decide⟩,⟨3960, by decide⟩,⟨3961, by decide⟩,⟨3962, by decide⟩,⟨3963, by decide⟩,⟨3964, by decide⟩,⟨3965, by decide⟩,⟨3966, by decide⟩,⟨3967, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 3840 128 := by decide
theorem part0_checked : nodeChecks rowsQ tailsQ part0 = true := by decide
theorem part1_checked : nodeChecks rowsQ tailsQ part1 = true := by decide
theorem part2_checked : nodeChecks rowsQ tailsQ part2 = true := by decide
theorem part3_checked : nodeChecks rowsQ tailsQ part3 = true := by decide
theorem part4_checked : nodeChecks rowsQ tailsQ part4 = true := by decide
theorem part5_checked : nodeChecks rowsQ tailsQ part5 = true := by decide
theorem part6_checked : nodeChecks rowsQ tailsQ part6 = true := by decide
theorem part7_checked : nodeChecks rowsQ tailsQ part7 = true := by decide
theorem chunk_checked : nodeChecks rowsQ tailsQ (blockIds 3840 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsQ tailsQ part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsQ tailsQ part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsQ tailsQ part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsQ tailsQ part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsQ tailsQ part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsQ tailsQ part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsQ tailsQ part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsQ tailsQ part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsQ tailsQ [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.N2
