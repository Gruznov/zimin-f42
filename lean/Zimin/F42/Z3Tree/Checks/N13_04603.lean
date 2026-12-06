import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04603`: IDs 4603 … 4730

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4603 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04603
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4603, by decide⟩,⟨4604, by decide⟩,⟨4605, by decide⟩,⟨4606, by decide⟩,⟨4607, by decide⟩,⟨4608, by decide⟩,⟨4609, by decide⟩,⟨4610, by decide⟩,⟨4611, by decide⟩,⟨4612, by decide⟩,⟨4613, by decide⟩,⟨4614, by decide⟩,⟨4615, by decide⟩,⟨4616, by decide⟩,⟨4617, by decide⟩,⟨4618, by decide⟩]
def part1 : List (Fin 77381) := [⟨4619, by decide⟩,⟨4620, by decide⟩,⟨4621, by decide⟩,⟨4622, by decide⟩,⟨4623, by decide⟩,⟨4624, by decide⟩,⟨4625, by decide⟩,⟨4626, by decide⟩,⟨4627, by decide⟩,⟨4628, by decide⟩,⟨4629, by decide⟩,⟨4630, by decide⟩,⟨4631, by decide⟩,⟨4632, by decide⟩,⟨4633, by decide⟩,⟨4634, by decide⟩]
def part2 : List (Fin 77381) := [⟨4635, by decide⟩,⟨4636, by decide⟩,⟨4637, by decide⟩,⟨4638, by decide⟩,⟨4639, by decide⟩,⟨4640, by decide⟩,⟨4641, by decide⟩,⟨4642, by decide⟩,⟨4643, by decide⟩,⟨4644, by decide⟩,⟨4645, by decide⟩,⟨4646, by decide⟩,⟨4647, by decide⟩,⟨4648, by decide⟩,⟨4649, by decide⟩,⟨4650, by decide⟩]
def part3 : List (Fin 77381) := [⟨4651, by decide⟩,⟨4652, by decide⟩,⟨4653, by decide⟩,⟨4654, by decide⟩,⟨4655, by decide⟩,⟨4656, by decide⟩,⟨4657, by decide⟩,⟨4658, by decide⟩,⟨4659, by decide⟩,⟨4660, by decide⟩,⟨4661, by decide⟩,⟨4662, by decide⟩,⟨4663, by decide⟩,⟨4664, by decide⟩,⟨4665, by decide⟩,⟨4666, by decide⟩]
def part4 : List (Fin 77381) := [⟨4667, by decide⟩,⟨4668, by decide⟩,⟨4669, by decide⟩,⟨4670, by decide⟩,⟨4671, by decide⟩,⟨4672, by decide⟩,⟨4673, by decide⟩,⟨4674, by decide⟩,⟨4675, by decide⟩,⟨4676, by decide⟩,⟨4677, by decide⟩,⟨4678, by decide⟩,⟨4679, by decide⟩,⟨4680, by decide⟩,⟨4681, by decide⟩,⟨4682, by decide⟩]
def part5 : List (Fin 77381) := [⟨4683, by decide⟩,⟨4684, by decide⟩,⟨4685, by decide⟩,⟨4686, by decide⟩,⟨4687, by decide⟩,⟨4688, by decide⟩,⟨4689, by decide⟩,⟨4690, by decide⟩,⟨4691, by decide⟩,⟨4692, by decide⟩,⟨4693, by decide⟩,⟨4694, by decide⟩,⟨4695, by decide⟩,⟨4696, by decide⟩,⟨4697, by decide⟩,⟨4698, by decide⟩]
def part6 : List (Fin 77381) := [⟨4699, by decide⟩,⟨4700, by decide⟩,⟨4701, by decide⟩,⟨4702, by decide⟩,⟨4703, by decide⟩,⟨4704, by decide⟩,⟨4705, by decide⟩,⟨4706, by decide⟩,⟨4707, by decide⟩,⟨4708, by decide⟩,⟨4709, by decide⟩,⟨4710, by decide⟩,⟨4711, by decide⟩,⟨4712, by decide⟩,⟨4713, by decide⟩,⟨4714, by decide⟩]
def part7 : List (Fin 77381) := [⟨4715, by decide⟩,⟨4716, by decide⟩,⟨4717, by decide⟩,⟨4718, by decide⟩,⟨4719, by decide⟩,⟨4720, by decide⟩,⟨4721, by decide⟩,⟨4722, by decide⟩,⟨4723, by decide⟩,⟨4724, by decide⟩,⟨4725, by decide⟩,⟨4726, by decide⟩,⟨4727, by decide⟩,⟨4728, by decide⟩,⟨4729, by decide⟩,⟨4730, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4603 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4603 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04603
