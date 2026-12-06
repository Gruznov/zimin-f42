import Zimin.F42.Z3Upto12.Table12

/-!
# Z3Upto12 — node checks `N4`: IDs 4096 … 4218

`chunk_checked` is `nodeChecks` on the extended table `rowsQ`/`tailsQ` over
`blockIds 4096 123`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.N4
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨4096, by decide⟩,⟨4097, by decide⟩,⟨4098, by decide⟩,⟨4099, by decide⟩,⟨4100, by decide⟩,⟨4101, by decide⟩,⟨4102, by decide⟩,⟨4103, by decide⟩,⟨4104, by decide⟩,⟨4105, by decide⟩,⟨4106, by decide⟩,⟨4107, by decide⟩,⟨4108, by decide⟩,⟨4109, by decide⟩,⟨4110, by decide⟩,⟨4111, by decide⟩]
def part1 : List (Fin 77381) := [⟨4112, by decide⟩,⟨4113, by decide⟩,⟨4114, by decide⟩,⟨4115, by decide⟩,⟨4116, by decide⟩,⟨4117, by decide⟩,⟨4118, by decide⟩,⟨4119, by decide⟩,⟨4120, by decide⟩,⟨4121, by decide⟩,⟨4122, by decide⟩,⟨4123, by decide⟩,⟨4124, by decide⟩,⟨4125, by decide⟩,⟨4126, by decide⟩,⟨4127, by decide⟩]
def part2 : List (Fin 77381) := [⟨4128, by decide⟩,⟨4129, by decide⟩,⟨4130, by decide⟩,⟨4131, by decide⟩,⟨4132, by decide⟩,⟨4133, by decide⟩,⟨4134, by decide⟩,⟨4135, by decide⟩,⟨4136, by decide⟩,⟨4137, by decide⟩,⟨4138, by decide⟩,⟨4139, by decide⟩,⟨4140, by decide⟩,⟨4141, by decide⟩,⟨4142, by decide⟩,⟨4143, by decide⟩]
def part3 : List (Fin 77381) := [⟨4144, by decide⟩,⟨4145, by decide⟩,⟨4146, by decide⟩,⟨4147, by decide⟩,⟨4148, by decide⟩,⟨4149, by decide⟩,⟨4150, by decide⟩,⟨4151, by decide⟩,⟨4152, by decide⟩,⟨4153, by decide⟩,⟨4154, by decide⟩,⟨4155, by decide⟩,⟨4156, by decide⟩,⟨4157, by decide⟩,⟨4158, by decide⟩,⟨4159, by decide⟩]
def part4 : List (Fin 77381) := [⟨4160, by decide⟩,⟨4161, by decide⟩,⟨4162, by decide⟩,⟨4163, by decide⟩,⟨4164, by decide⟩,⟨4165, by decide⟩,⟨4166, by decide⟩,⟨4167, by decide⟩,⟨4168, by decide⟩,⟨4169, by decide⟩,⟨4170, by decide⟩,⟨4171, by decide⟩,⟨4172, by decide⟩,⟨4173, by decide⟩,⟨4174, by decide⟩,⟨4175, by decide⟩]
def part5 : List (Fin 77381) := [⟨4176, by decide⟩,⟨4177, by decide⟩,⟨4178, by decide⟩,⟨4179, by decide⟩,⟨4180, by decide⟩,⟨4181, by decide⟩,⟨4182, by decide⟩,⟨4183, by decide⟩,⟨4184, by decide⟩,⟨4185, by decide⟩,⟨4186, by decide⟩,⟨4187, by decide⟩,⟨4188, by decide⟩,⟨4189, by decide⟩,⟨4190, by decide⟩,⟨4191, by decide⟩]
def part6 : List (Fin 77381) := [⟨4192, by decide⟩,⟨4193, by decide⟩,⟨4194, by decide⟩,⟨4195, by decide⟩,⟨4196, by decide⟩,⟨4197, by decide⟩,⟨4198, by decide⟩,⟨4199, by decide⟩,⟨4200, by decide⟩,⟨4201, by decide⟩,⟨4202, by decide⟩,⟨4203, by decide⟩,⟨4204, by decide⟩,⟨4205, by decide⟩,⟨4206, by decide⟩,⟨4207, by decide⟩]
def part7 : List (Fin 77381) := [⟨4208, by decide⟩,⟨4209, by decide⟩,⟨4210, by decide⟩,⟨4211, by decide⟩,⟨4212, by decide⟩,⟨4213, by decide⟩,⟨4214, by decide⟩,⟨4215, by decide⟩,⟨4216, by decide⟩,⟨4217, by decide⟩,⟨4218, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4096 123 := by decide
theorem part0_checked : nodeChecks rowsQ tailsQ part0 = true := by decide
theorem part1_checked : nodeChecks rowsQ tailsQ part1 = true := by decide
theorem part2_checked : nodeChecks rowsQ tailsQ part2 = true := by decide
theorem part3_checked : nodeChecks rowsQ tailsQ part3 = true := by decide
theorem part4_checked : nodeChecks rowsQ tailsQ part4 = true := by decide
theorem part5_checked : nodeChecks rowsQ tailsQ part5 = true := by decide
theorem part6_checked : nodeChecks rowsQ tailsQ part6 = true := by decide
theorem part7_checked : nodeChecks rowsQ tailsQ part7 = true := by decide
theorem chunk_checked : nodeChecks rowsQ tailsQ (blockIds 4096 123) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rowsQ tailsQ part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rowsQ tailsQ part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rowsQ tailsQ part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rowsQ tailsQ part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rowsQ tailsQ part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rowsQ tailsQ part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rowsQ tailsQ part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rowsQ tailsQ part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rowsQ tailsQ [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.N4
