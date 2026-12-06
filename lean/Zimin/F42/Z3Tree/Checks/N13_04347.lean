import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04347`: IDs 4347 … 4474

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4347 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04347
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4347, by decide⟩,⟨4348, by decide⟩,⟨4349, by decide⟩,⟨4350, by decide⟩,⟨4351, by decide⟩,⟨4352, by decide⟩,⟨4353, by decide⟩,⟨4354, by decide⟩,⟨4355, by decide⟩,⟨4356, by decide⟩,⟨4357, by decide⟩,⟨4358, by decide⟩,⟨4359, by decide⟩,⟨4360, by decide⟩,⟨4361, by decide⟩,⟨4362, by decide⟩]
def part1 : List (Fin 77381) := [⟨4363, by decide⟩,⟨4364, by decide⟩,⟨4365, by decide⟩,⟨4366, by decide⟩,⟨4367, by decide⟩,⟨4368, by decide⟩,⟨4369, by decide⟩,⟨4370, by decide⟩,⟨4371, by decide⟩,⟨4372, by decide⟩,⟨4373, by decide⟩,⟨4374, by decide⟩,⟨4375, by decide⟩,⟨4376, by decide⟩,⟨4377, by decide⟩,⟨4378, by decide⟩]
def part2 : List (Fin 77381) := [⟨4379, by decide⟩,⟨4380, by decide⟩,⟨4381, by decide⟩,⟨4382, by decide⟩,⟨4383, by decide⟩,⟨4384, by decide⟩,⟨4385, by decide⟩,⟨4386, by decide⟩,⟨4387, by decide⟩,⟨4388, by decide⟩,⟨4389, by decide⟩,⟨4390, by decide⟩,⟨4391, by decide⟩,⟨4392, by decide⟩,⟨4393, by decide⟩,⟨4394, by decide⟩]
def part3 : List (Fin 77381) := [⟨4395, by decide⟩,⟨4396, by decide⟩,⟨4397, by decide⟩,⟨4398, by decide⟩,⟨4399, by decide⟩,⟨4400, by decide⟩,⟨4401, by decide⟩,⟨4402, by decide⟩,⟨4403, by decide⟩,⟨4404, by decide⟩,⟨4405, by decide⟩,⟨4406, by decide⟩,⟨4407, by decide⟩,⟨4408, by decide⟩,⟨4409, by decide⟩,⟨4410, by decide⟩]
def part4 : List (Fin 77381) := [⟨4411, by decide⟩,⟨4412, by decide⟩,⟨4413, by decide⟩,⟨4414, by decide⟩,⟨4415, by decide⟩,⟨4416, by decide⟩,⟨4417, by decide⟩,⟨4418, by decide⟩,⟨4419, by decide⟩,⟨4420, by decide⟩,⟨4421, by decide⟩,⟨4422, by decide⟩,⟨4423, by decide⟩,⟨4424, by decide⟩,⟨4425, by decide⟩,⟨4426, by decide⟩]
def part5 : List (Fin 77381) := [⟨4427, by decide⟩,⟨4428, by decide⟩,⟨4429, by decide⟩,⟨4430, by decide⟩,⟨4431, by decide⟩,⟨4432, by decide⟩,⟨4433, by decide⟩,⟨4434, by decide⟩,⟨4435, by decide⟩,⟨4436, by decide⟩,⟨4437, by decide⟩,⟨4438, by decide⟩,⟨4439, by decide⟩,⟨4440, by decide⟩,⟨4441, by decide⟩,⟨4442, by decide⟩]
def part6 : List (Fin 77381) := [⟨4443, by decide⟩,⟨4444, by decide⟩,⟨4445, by decide⟩,⟨4446, by decide⟩,⟨4447, by decide⟩,⟨4448, by decide⟩,⟨4449, by decide⟩,⟨4450, by decide⟩,⟨4451, by decide⟩,⟨4452, by decide⟩,⟨4453, by decide⟩,⟨4454, by decide⟩,⟨4455, by decide⟩,⟨4456, by decide⟩,⟨4457, by decide⟩,⟨4458, by decide⟩]
def part7 : List (Fin 77381) := [⟨4459, by decide⟩,⟨4460, by decide⟩,⟨4461, by decide⟩,⟨4462, by decide⟩,⟨4463, by decide⟩,⟨4464, by decide⟩,⟨4465, by decide⟩,⟨4466, by decide⟩,⟨4467, by decide⟩,⟨4468, by decide⟩,⟨4469, by decide⟩,⟨4470, by decide⟩,⟨4471, by decide⟩,⟨4472, by decide⟩,⟨4473, by decide⟩,⟨4474, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4347 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4347 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04347
