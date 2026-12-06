import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04731`: IDs 4731 … 4858

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4731 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04731
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4731, by decide⟩,⟨4732, by decide⟩,⟨4733, by decide⟩,⟨4734, by decide⟩,⟨4735, by decide⟩,⟨4736, by decide⟩,⟨4737, by decide⟩,⟨4738, by decide⟩,⟨4739, by decide⟩,⟨4740, by decide⟩,⟨4741, by decide⟩,⟨4742, by decide⟩,⟨4743, by decide⟩,⟨4744, by decide⟩,⟨4745, by decide⟩,⟨4746, by decide⟩]
def part1 : List (Fin 77381) := [⟨4747, by decide⟩,⟨4748, by decide⟩,⟨4749, by decide⟩,⟨4750, by decide⟩,⟨4751, by decide⟩,⟨4752, by decide⟩,⟨4753, by decide⟩,⟨4754, by decide⟩,⟨4755, by decide⟩,⟨4756, by decide⟩,⟨4757, by decide⟩,⟨4758, by decide⟩,⟨4759, by decide⟩,⟨4760, by decide⟩,⟨4761, by decide⟩,⟨4762, by decide⟩]
def part2 : List (Fin 77381) := [⟨4763, by decide⟩,⟨4764, by decide⟩,⟨4765, by decide⟩,⟨4766, by decide⟩,⟨4767, by decide⟩,⟨4768, by decide⟩,⟨4769, by decide⟩,⟨4770, by decide⟩,⟨4771, by decide⟩,⟨4772, by decide⟩,⟨4773, by decide⟩,⟨4774, by decide⟩,⟨4775, by decide⟩,⟨4776, by decide⟩,⟨4777, by decide⟩,⟨4778, by decide⟩]
def part3 : List (Fin 77381) := [⟨4779, by decide⟩,⟨4780, by decide⟩,⟨4781, by decide⟩,⟨4782, by decide⟩,⟨4783, by decide⟩,⟨4784, by decide⟩,⟨4785, by decide⟩,⟨4786, by decide⟩,⟨4787, by decide⟩,⟨4788, by decide⟩,⟨4789, by decide⟩,⟨4790, by decide⟩,⟨4791, by decide⟩,⟨4792, by decide⟩,⟨4793, by decide⟩,⟨4794, by decide⟩]
def part4 : List (Fin 77381) := [⟨4795, by decide⟩,⟨4796, by decide⟩,⟨4797, by decide⟩,⟨4798, by decide⟩,⟨4799, by decide⟩,⟨4800, by decide⟩,⟨4801, by decide⟩,⟨4802, by decide⟩,⟨4803, by decide⟩,⟨4804, by decide⟩,⟨4805, by decide⟩,⟨4806, by decide⟩,⟨4807, by decide⟩,⟨4808, by decide⟩,⟨4809, by decide⟩,⟨4810, by decide⟩]
def part5 : List (Fin 77381) := [⟨4811, by decide⟩,⟨4812, by decide⟩,⟨4813, by decide⟩,⟨4814, by decide⟩,⟨4815, by decide⟩,⟨4816, by decide⟩,⟨4817, by decide⟩,⟨4818, by decide⟩,⟨4819, by decide⟩,⟨4820, by decide⟩,⟨4821, by decide⟩,⟨4822, by decide⟩,⟨4823, by decide⟩,⟨4824, by decide⟩,⟨4825, by decide⟩,⟨4826, by decide⟩]
def part6 : List (Fin 77381) := [⟨4827, by decide⟩,⟨4828, by decide⟩,⟨4829, by decide⟩,⟨4830, by decide⟩,⟨4831, by decide⟩,⟨4832, by decide⟩,⟨4833, by decide⟩,⟨4834, by decide⟩,⟨4835, by decide⟩,⟨4836, by decide⟩,⟨4837, by decide⟩,⟨4838, by decide⟩,⟨4839, by decide⟩,⟨4840, by decide⟩,⟨4841, by decide⟩,⟨4842, by decide⟩]
def part7 : List (Fin 77381) := [⟨4843, by decide⟩,⟨4844, by decide⟩,⟨4845, by decide⟩,⟨4846, by decide⟩,⟨4847, by decide⟩,⟨4848, by decide⟩,⟨4849, by decide⟩,⟨4850, by decide⟩,⟨4851, by decide⟩,⟨4852, by decide⟩,⟨4853, by decide⟩,⟨4854, by decide⟩,⟨4855, by decide⟩,⟨4856, by decide⟩,⟨4857, by decide⟩,⟨4858, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4731 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4731 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04731
