import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04219`: IDs 4219 … 4346

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4219 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04219
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4219, by decide⟩,⟨4220, by decide⟩,⟨4221, by decide⟩,⟨4222, by decide⟩,⟨4223, by decide⟩,⟨4224, by decide⟩,⟨4225, by decide⟩,⟨4226, by decide⟩,⟨4227, by decide⟩,⟨4228, by decide⟩,⟨4229, by decide⟩,⟨4230, by decide⟩,⟨4231, by decide⟩,⟨4232, by decide⟩,⟨4233, by decide⟩,⟨4234, by decide⟩]
def part1 : List (Fin 77381) := [⟨4235, by decide⟩,⟨4236, by decide⟩,⟨4237, by decide⟩,⟨4238, by decide⟩,⟨4239, by decide⟩,⟨4240, by decide⟩,⟨4241, by decide⟩,⟨4242, by decide⟩,⟨4243, by decide⟩,⟨4244, by decide⟩,⟨4245, by decide⟩,⟨4246, by decide⟩,⟨4247, by decide⟩,⟨4248, by decide⟩,⟨4249, by decide⟩,⟨4250, by decide⟩]
def part2 : List (Fin 77381) := [⟨4251, by decide⟩,⟨4252, by decide⟩,⟨4253, by decide⟩,⟨4254, by decide⟩,⟨4255, by decide⟩,⟨4256, by decide⟩,⟨4257, by decide⟩,⟨4258, by decide⟩,⟨4259, by decide⟩,⟨4260, by decide⟩,⟨4261, by decide⟩,⟨4262, by decide⟩,⟨4263, by decide⟩,⟨4264, by decide⟩,⟨4265, by decide⟩,⟨4266, by decide⟩]
def part3 : List (Fin 77381) := [⟨4267, by decide⟩,⟨4268, by decide⟩,⟨4269, by decide⟩,⟨4270, by decide⟩,⟨4271, by decide⟩,⟨4272, by decide⟩,⟨4273, by decide⟩,⟨4274, by decide⟩,⟨4275, by decide⟩,⟨4276, by decide⟩,⟨4277, by decide⟩,⟨4278, by decide⟩,⟨4279, by decide⟩,⟨4280, by decide⟩,⟨4281, by decide⟩,⟨4282, by decide⟩]
def part4 : List (Fin 77381) := [⟨4283, by decide⟩,⟨4284, by decide⟩,⟨4285, by decide⟩,⟨4286, by decide⟩,⟨4287, by decide⟩,⟨4288, by decide⟩,⟨4289, by decide⟩,⟨4290, by decide⟩,⟨4291, by decide⟩,⟨4292, by decide⟩,⟨4293, by decide⟩,⟨4294, by decide⟩,⟨4295, by decide⟩,⟨4296, by decide⟩,⟨4297, by decide⟩,⟨4298, by decide⟩]
def part5 : List (Fin 77381) := [⟨4299, by decide⟩,⟨4300, by decide⟩,⟨4301, by decide⟩,⟨4302, by decide⟩,⟨4303, by decide⟩,⟨4304, by decide⟩,⟨4305, by decide⟩,⟨4306, by decide⟩,⟨4307, by decide⟩,⟨4308, by decide⟩,⟨4309, by decide⟩,⟨4310, by decide⟩,⟨4311, by decide⟩,⟨4312, by decide⟩,⟨4313, by decide⟩,⟨4314, by decide⟩]
def part6 : List (Fin 77381) := [⟨4315, by decide⟩,⟨4316, by decide⟩,⟨4317, by decide⟩,⟨4318, by decide⟩,⟨4319, by decide⟩,⟨4320, by decide⟩,⟨4321, by decide⟩,⟨4322, by decide⟩,⟨4323, by decide⟩,⟨4324, by decide⟩,⟨4325, by decide⟩,⟨4326, by decide⟩,⟨4327, by decide⟩,⟨4328, by decide⟩,⟨4329, by decide⟩,⟨4330, by decide⟩]
def part7 : List (Fin 77381) := [⟨4331, by decide⟩,⟨4332, by decide⟩,⟨4333, by decide⟩,⟨4334, by decide⟩,⟨4335, by decide⟩,⟨4336, by decide⟩,⟨4337, by decide⟩,⟨4338, by decide⟩,⟨4339, by decide⟩,⟨4340, by decide⟩,⟨4341, by decide⟩,⟨4342, by decide⟩,⟨4343, by decide⟩,⟨4344, by decide⟩,⟨4345, by decide⟩,⟨4346, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4219 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4219 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04219
