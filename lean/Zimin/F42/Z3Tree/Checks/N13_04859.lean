import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_04859`: IDs 4859 … 4986

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 4859 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_04859
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨4859, by decide⟩,⟨4860, by decide⟩,⟨4861, by decide⟩,⟨4862, by decide⟩,⟨4863, by decide⟩,⟨4864, by decide⟩,⟨4865, by decide⟩,⟨4866, by decide⟩,⟨4867, by decide⟩,⟨4868, by decide⟩,⟨4869, by decide⟩,⟨4870, by decide⟩,⟨4871, by decide⟩,⟨4872, by decide⟩,⟨4873, by decide⟩,⟨4874, by decide⟩]
def part1 : List (Fin 77381) := [⟨4875, by decide⟩,⟨4876, by decide⟩,⟨4877, by decide⟩,⟨4878, by decide⟩,⟨4879, by decide⟩,⟨4880, by decide⟩,⟨4881, by decide⟩,⟨4882, by decide⟩,⟨4883, by decide⟩,⟨4884, by decide⟩,⟨4885, by decide⟩,⟨4886, by decide⟩,⟨4887, by decide⟩,⟨4888, by decide⟩,⟨4889, by decide⟩,⟨4890, by decide⟩]
def part2 : List (Fin 77381) := [⟨4891, by decide⟩,⟨4892, by decide⟩,⟨4893, by decide⟩,⟨4894, by decide⟩,⟨4895, by decide⟩,⟨4896, by decide⟩,⟨4897, by decide⟩,⟨4898, by decide⟩,⟨4899, by decide⟩,⟨4900, by decide⟩,⟨4901, by decide⟩,⟨4902, by decide⟩,⟨4903, by decide⟩,⟨4904, by decide⟩,⟨4905, by decide⟩,⟨4906, by decide⟩]
def part3 : List (Fin 77381) := [⟨4907, by decide⟩,⟨4908, by decide⟩,⟨4909, by decide⟩,⟨4910, by decide⟩,⟨4911, by decide⟩,⟨4912, by decide⟩,⟨4913, by decide⟩,⟨4914, by decide⟩,⟨4915, by decide⟩,⟨4916, by decide⟩,⟨4917, by decide⟩,⟨4918, by decide⟩,⟨4919, by decide⟩,⟨4920, by decide⟩,⟨4921, by decide⟩,⟨4922, by decide⟩]
def part4 : List (Fin 77381) := [⟨4923, by decide⟩,⟨4924, by decide⟩,⟨4925, by decide⟩,⟨4926, by decide⟩,⟨4927, by decide⟩,⟨4928, by decide⟩,⟨4929, by decide⟩,⟨4930, by decide⟩,⟨4931, by decide⟩,⟨4932, by decide⟩,⟨4933, by decide⟩,⟨4934, by decide⟩,⟨4935, by decide⟩,⟨4936, by decide⟩,⟨4937, by decide⟩,⟨4938, by decide⟩]
def part5 : List (Fin 77381) := [⟨4939, by decide⟩,⟨4940, by decide⟩,⟨4941, by decide⟩,⟨4942, by decide⟩,⟨4943, by decide⟩,⟨4944, by decide⟩,⟨4945, by decide⟩,⟨4946, by decide⟩,⟨4947, by decide⟩,⟨4948, by decide⟩,⟨4949, by decide⟩,⟨4950, by decide⟩,⟨4951, by decide⟩,⟨4952, by decide⟩,⟨4953, by decide⟩,⟨4954, by decide⟩]
def part6 : List (Fin 77381) := [⟨4955, by decide⟩,⟨4956, by decide⟩,⟨4957, by decide⟩,⟨4958, by decide⟩,⟨4959, by decide⟩,⟨4960, by decide⟩,⟨4961, by decide⟩,⟨4962, by decide⟩,⟨4963, by decide⟩,⟨4964, by decide⟩,⟨4965, by decide⟩,⟨4966, by decide⟩,⟨4967, by decide⟩,⟨4968, by decide⟩,⟨4969, by decide⟩,⟨4970, by decide⟩]
def part7 : List (Fin 77381) := [⟨4971, by decide⟩,⟨4972, by decide⟩,⟨4973, by decide⟩,⟨4974, by decide⟩,⟨4975, by decide⟩,⟨4976, by decide⟩,⟨4977, by decide⟩,⟨4978, by decide⟩,⟨4979, by decide⟩,⟨4980, by decide⟩,⟨4981, by decide⟩,⟨4982, by decide⟩,⟨4983, by decide⟩,⟨4984, by decide⟩,⟨4985, by decide⟩,⟨4986, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 4859 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 4859 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_04859
