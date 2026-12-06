import Zimin.F42.Z3Upto12.Rows12

/-!
# Z3Upto12 — check module `O6`: IDs 4094 … 4218

`chunk_checked`: the length of `wordAtQ k` equals its class `lenOf k` and, below 4218, the shortlex key strictly
increases from `k` to `k + 1` (`ordOkQ`), over `List.range' 4094 125`, proved in 8 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.O6
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [4094, 4095, 4096, 4097, 4098, 4099, 4100, 4101, 4102, 4103, 4104, 4105, 4106, 4107, 4108, 4109]
def part1 : List ℕ := [4110, 4111, 4112, 4113, 4114, 4115, 4116, 4117, 4118, 4119, 4120, 4121, 4122, 4123, 4124, 4125]
def part2 : List ℕ := [4126, 4127, 4128, 4129, 4130, 4131, 4132, 4133, 4134, 4135, 4136, 4137, 4138, 4139, 4140, 4141]
def part3 : List ℕ := [4142, 4143, 4144, 4145, 4146, 4147, 4148, 4149, 4150, 4151, 4152, 4153, 4154, 4155, 4156, 4157]
def part4 : List ℕ := [4158, 4159, 4160, 4161, 4162, 4163, 4164, 4165, 4166, 4167, 4168, 4169, 4170, 4171, 4172, 4173]
def part5 : List ℕ := [4174, 4175, 4176, 4177, 4178, 4179, 4180, 4181, 4182, 4183, 4184, 4185, 4186, 4187, 4188, 4189]
def part6 : List ℕ := [4190, 4191, 4192, 4193, 4194, 4195, 4196, 4197, 4198, 4199, 4200, 4201, 4202, 4203, 4204, 4205]
def part7 : List ℕ := [4206, 4207, 4208, 4209, 4210, 4211, 4212, 4213, 4214, 4215, 4216, 4217, 4218]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4094 125 := by decide
theorem part0_checked : part0.all ordOkQ = true := by decide
theorem part1_checked : part1.all ordOkQ = true := by decide
theorem part2_checked : part2.all ordOkQ = true := by decide
theorem part3_checked : part3.all ordOkQ = true := by decide
theorem part4_checked : part4.all ordOkQ = true := by decide
theorem part5_checked : part5.all ordOkQ = true := by decide
theorem part6_checked : part6.all ordOkQ = true := by decide
theorem part7_checked : part7.all ordOkQ = true := by decide
theorem chunk_checked : (List.range' 4094 125).all ordOkQ = true := by
  rw [← parts_exact]
  exact (all_append_true ordOkQ part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true ordOkQ part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true ordOkQ part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true ordOkQ part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true ordOkQ part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true ordOkQ part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true ordOkQ part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Upto12.Checks.O6
