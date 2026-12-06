import Zimin.F42.Z3Upto12.Table12

/-!
# Z3Upto12 — node checks `N3`: IDs 3968 … 4095

`chunk_checked` is `nodeChecks` on the extended table `rowsQ`/`tailsQ` over
`blockIds 3968 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.N3
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨3968, by decide⟩,⟨3969, by decide⟩,⟨3970, by decide⟩,⟨3971, by decide⟩,⟨3972, by decide⟩,⟨3973, by decide⟩,⟨3974, by decide⟩,⟨3975, by decide⟩,⟨3976, by decide⟩,⟨3977, by decide⟩,⟨3978, by decide⟩,⟨3979, by decide⟩,⟨3980, by decide⟩,⟨3981, by decide⟩,⟨3982, by decide⟩,⟨3983, by decide⟩]
def part1 : List (Fin 77381) := [⟨3984, by decide⟩,⟨3985, by decide⟩,⟨3986, by decide⟩,⟨3987, by decide⟩,⟨3988, by decide⟩,⟨3989, by decide⟩,⟨3990, by decide⟩,⟨3991, by decide⟩,⟨3992, by decide⟩,⟨3993, by decide⟩,⟨3994, by decide⟩,⟨3995, by decide⟩,⟨3996, by decide⟩,⟨3997, by decide⟩,⟨3998, by decide⟩,⟨3999, by decide⟩]
def part2 : List (Fin 77381) := [⟨4000, by decide⟩,⟨4001, by decide⟩,⟨4002, by decide⟩,⟨4003, by decide⟩,⟨4004, by decide⟩,⟨4005, by decide⟩,⟨4006, by decide⟩,⟨4007, by decide⟩,⟨4008, by decide⟩,⟨4009, by decide⟩,⟨4010, by decide⟩,⟨4011, by decide⟩,⟨4012, by decide⟩,⟨4013, by decide⟩,⟨4014, by decide⟩,⟨4015, by decide⟩]
def part3 : List (Fin 77381) := [⟨4016, by decide⟩,⟨4017, by decide⟩,⟨4018, by decide⟩,⟨4019, by decide⟩,⟨4020, by decide⟩,⟨4021, by decide⟩,⟨4022, by decide⟩,⟨4023, by decide⟩,⟨4024, by decide⟩,⟨4025, by decide⟩,⟨4026, by decide⟩,⟨4027, by decide⟩,⟨4028, by decide⟩,⟨4029, by decide⟩,⟨4030, by decide⟩,⟨4031, by decide⟩]
def part4 : List (Fin 77381) := [⟨4032, by decide⟩,⟨4033, by decide⟩,⟨4034, by decide⟩,⟨4035, by decide⟩,⟨4036, by decide⟩,⟨4037, by decide⟩,⟨4038, by decide⟩,⟨4039, by decide⟩,⟨4040, by decide⟩,⟨4041, by decide⟩,⟨4042, by decide⟩,⟨4043, by decide⟩,⟨4044, by decide⟩,⟨4045, by decide⟩,⟨4046, by decide⟩,⟨4047, by decide⟩]
def part5 : List (Fin 77381) := [⟨4048, by decide⟩,⟨4049, by decide⟩,⟨4050, by decide⟩,⟨4051, by decide⟩,⟨4052, by decide⟩,⟨4053, by decide⟩,⟨4054, by decide⟩,⟨4055, by decide⟩,⟨4056, by decide⟩,⟨4057, by decide⟩,⟨4058, by decide⟩,⟨4059, by decide⟩,⟨4060, by decide⟩,⟨4061, by decide⟩,⟨4062, by decide⟩,⟨4063, by decide⟩]
def part6 : List (Fin 77381) := [⟨4064, by decide⟩,⟨4065, by decide⟩,⟨4066, by decide⟩,⟨4067, by decide⟩,⟨4068, by decide⟩,⟨4069, by decide⟩,⟨4070, by decide⟩,⟨4071, by decide⟩,⟨4072, by decide⟩,⟨4073, by decide⟩,⟨4074, by decide⟩,⟨4075, by decide⟩,⟨4076, by decide⟩,⟨4077, by decide⟩,⟨4078, by decide⟩,⟨4079, by decide⟩]
def part7 : List (Fin 77381) := [⟨4080, by decide⟩,⟨4081, by decide⟩,⟨4082, by decide⟩,⟨4083, by decide⟩,⟨4084, by decide⟩,⟨4085, by decide⟩,⟨4086, by decide⟩,⟨4087, by decide⟩,⟨4088, by decide⟩,⟨4089, by decide⟩,⟨4090, by decide⟩,⟨4091, by decide⟩,⟨4092, by decide⟩,⟨4093, by decide⟩,⟨4094, by decide⟩,⟨4095, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 3968 128 := by decide
theorem part0_checked : nodeChecks rowsQ tailsQ part0 = true := by decide
theorem part1_checked : nodeChecks rowsQ tailsQ part1 = true := by decide
theorem part2_checked : nodeChecks rowsQ tailsQ part2 = true := by decide
theorem part3_checked : nodeChecks rowsQ tailsQ part3 = true := by decide
theorem part4_checked : nodeChecks rowsQ tailsQ part4 = true := by decide
theorem part5_checked : nodeChecks rowsQ tailsQ part5 = true := by decide
theorem part6_checked : nodeChecks rowsQ tailsQ part6 = true := by decide
theorem part7_checked : nodeChecks rowsQ tailsQ part7 = true := by decide
theorem chunk_checked : nodeChecks rowsQ tailsQ (blockIds 3968 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsQ tailsQ part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsQ tailsQ part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsQ tailsQ part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsQ tailsQ part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsQ tailsQ part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsQ tailsQ part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsQ tailsQ part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsQ tailsQ part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsQ tailsQ [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.N3
