import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04475`: IDs 4475 … 4602

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4475 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04475
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4475, by decide⟩,⟨4476, by decide⟩,⟨4477, by decide⟩,⟨4478, by decide⟩,⟨4479, by decide⟩,⟨4480, by decide⟩,⟨4481, by decide⟩,⟨4482, by decide⟩,⟨4483, by decide⟩,⟨4484, by decide⟩,⟨4485, by decide⟩,⟨4486, by decide⟩,⟨4487, by decide⟩,⟨4488, by decide⟩,⟨4489, by decide⟩,⟨4490, by decide⟩]
def part1 : List (Fin 77381) := [⟨4491, by decide⟩,⟨4492, by decide⟩,⟨4493, by decide⟩,⟨4494, by decide⟩,⟨4495, by decide⟩,⟨4496, by decide⟩,⟨4497, by decide⟩,⟨4498, by decide⟩,⟨4499, by decide⟩,⟨4500, by decide⟩,⟨4501, by decide⟩,⟨4502, by decide⟩,⟨4503, by decide⟩,⟨4504, by decide⟩,⟨4505, by decide⟩,⟨4506, by decide⟩]
def part2 : List (Fin 77381) := [⟨4507, by decide⟩,⟨4508, by decide⟩,⟨4509, by decide⟩,⟨4510, by decide⟩,⟨4511, by decide⟩,⟨4512, by decide⟩,⟨4513, by decide⟩,⟨4514, by decide⟩,⟨4515, by decide⟩,⟨4516, by decide⟩,⟨4517, by decide⟩,⟨4518, by decide⟩,⟨4519, by decide⟩,⟨4520, by decide⟩,⟨4521, by decide⟩,⟨4522, by decide⟩]
def part3 : List (Fin 77381) := [⟨4523, by decide⟩,⟨4524, by decide⟩,⟨4525, by decide⟩,⟨4526, by decide⟩,⟨4527, by decide⟩,⟨4528, by decide⟩,⟨4529, by decide⟩,⟨4530, by decide⟩,⟨4531, by decide⟩,⟨4532, by decide⟩,⟨4533, by decide⟩,⟨4534, by decide⟩,⟨4535, by decide⟩,⟨4536, by decide⟩,⟨4537, by decide⟩,⟨4538, by decide⟩]
def part4 : List (Fin 77381) := [⟨4539, by decide⟩,⟨4540, by decide⟩,⟨4541, by decide⟩,⟨4542, by decide⟩,⟨4543, by decide⟩,⟨4544, by decide⟩,⟨4545, by decide⟩,⟨4546, by decide⟩,⟨4547, by decide⟩,⟨4548, by decide⟩,⟨4549, by decide⟩,⟨4550, by decide⟩,⟨4551, by decide⟩,⟨4552, by decide⟩,⟨4553, by decide⟩,⟨4554, by decide⟩]
def part5 : List (Fin 77381) := [⟨4555, by decide⟩,⟨4556, by decide⟩,⟨4557, by decide⟩,⟨4558, by decide⟩,⟨4559, by decide⟩,⟨4560, by decide⟩,⟨4561, by decide⟩,⟨4562, by decide⟩,⟨4563, by decide⟩,⟨4564, by decide⟩,⟨4565, by decide⟩,⟨4566, by decide⟩,⟨4567, by decide⟩,⟨4568, by decide⟩,⟨4569, by decide⟩,⟨4570, by decide⟩]
def part6 : List (Fin 77381) := [⟨4571, by decide⟩,⟨4572, by decide⟩,⟨4573, by decide⟩,⟨4574, by decide⟩,⟨4575, by decide⟩,⟨4576, by decide⟩,⟨4577, by decide⟩,⟨4578, by decide⟩,⟨4579, by decide⟩,⟨4580, by decide⟩,⟨4581, by decide⟩,⟨4582, by decide⟩,⟨4583, by decide⟩,⟨4584, by decide⟩,⟨4585, by decide⟩,⟨4586, by decide⟩]
def part7 : List (Fin 77381) := [⟨4587, by decide⟩,⟨4588, by decide⟩,⟨4589, by decide⟩,⟨4590, by decide⟩,⟨4591, by decide⟩,⟨4592, by decide⟩,⟨4593, by decide⟩,⟨4594, by decide⟩,⟨4595, by decide⟩,⟨4596, by decide⟩,⟨4597, by decide⟩,⟨4598, by decide⟩,⟨4599, by decide⟩,⟨4600, by decide⟩,⟨4601, by decide⟩,⟨4602, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4475 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4475 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04475
