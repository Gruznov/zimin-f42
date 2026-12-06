import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_05115`: IDs 5115 … 5242

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 5115 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_05115
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨5115, by decide⟩,⟨5116, by decide⟩,⟨5117, by decide⟩,⟨5118, by decide⟩,⟨5119, by decide⟩,⟨5120, by decide⟩,⟨5121, by decide⟩,⟨5122, by decide⟩,⟨5123, by decide⟩,⟨5124, by decide⟩,⟨5125, by decide⟩,⟨5126, by decide⟩,⟨5127, by decide⟩,⟨5128, by decide⟩,⟨5129, by decide⟩,⟨5130, by decide⟩]
def part1 : List (Fin 77381) := [⟨5131, by decide⟩,⟨5132, by decide⟩,⟨5133, by decide⟩,⟨5134, by decide⟩,⟨5135, by decide⟩,⟨5136, by decide⟩,⟨5137, by decide⟩,⟨5138, by decide⟩,⟨5139, by decide⟩,⟨5140, by decide⟩,⟨5141, by decide⟩,⟨5142, by decide⟩,⟨5143, by decide⟩,⟨5144, by decide⟩,⟨5145, by decide⟩,⟨5146, by decide⟩]
def part2 : List (Fin 77381) := [⟨5147, by decide⟩,⟨5148, by decide⟩,⟨5149, by decide⟩,⟨5150, by decide⟩,⟨5151, by decide⟩,⟨5152, by decide⟩,⟨5153, by decide⟩,⟨5154, by decide⟩,⟨5155, by decide⟩,⟨5156, by decide⟩,⟨5157, by decide⟩,⟨5158, by decide⟩,⟨5159, by decide⟩,⟨5160, by decide⟩,⟨5161, by decide⟩,⟨5162, by decide⟩]
def part3 : List (Fin 77381) := [⟨5163, by decide⟩,⟨5164, by decide⟩,⟨5165, by decide⟩,⟨5166, by decide⟩,⟨5167, by decide⟩,⟨5168, by decide⟩,⟨5169, by decide⟩,⟨5170, by decide⟩,⟨5171, by decide⟩,⟨5172, by decide⟩,⟨5173, by decide⟩,⟨5174, by decide⟩,⟨5175, by decide⟩,⟨5176, by decide⟩,⟨5177, by decide⟩,⟨5178, by decide⟩]
def part4 : List (Fin 77381) := [⟨5179, by decide⟩,⟨5180, by decide⟩,⟨5181, by decide⟩,⟨5182, by decide⟩,⟨5183, by decide⟩,⟨5184, by decide⟩,⟨5185, by decide⟩,⟨5186, by decide⟩,⟨5187, by decide⟩,⟨5188, by decide⟩,⟨5189, by decide⟩,⟨5190, by decide⟩,⟨5191, by decide⟩,⟨5192, by decide⟩,⟨5193, by decide⟩,⟨5194, by decide⟩]
def part5 : List (Fin 77381) := [⟨5195, by decide⟩,⟨5196, by decide⟩,⟨5197, by decide⟩,⟨5198, by decide⟩,⟨5199, by decide⟩,⟨5200, by decide⟩,⟨5201, by decide⟩,⟨5202, by decide⟩,⟨5203, by decide⟩,⟨5204, by decide⟩,⟨5205, by decide⟩,⟨5206, by decide⟩,⟨5207, by decide⟩,⟨5208, by decide⟩,⟨5209, by decide⟩,⟨5210, by decide⟩]
def part6 : List (Fin 77381) := [⟨5211, by decide⟩,⟨5212, by decide⟩,⟨5213, by decide⟩,⟨5214, by decide⟩,⟨5215, by decide⟩,⟨5216, by decide⟩,⟨5217, by decide⟩,⟨5218, by decide⟩,⟨5219, by decide⟩,⟨5220, by decide⟩,⟨5221, by decide⟩,⟨5222, by decide⟩,⟨5223, by decide⟩,⟨5224, by decide⟩,⟨5225, by decide⟩,⟨5226, by decide⟩]
def part7 : List (Fin 77381) := [⟨5227, by decide⟩,⟨5228, by decide⟩,⟨5229, by decide⟩,⟨5230, by decide⟩,⟨5231, by decide⟩,⟨5232, by decide⟩,⟨5233, by decide⟩,⟨5234, by decide⟩,⟨5235, by decide⟩,⟨5236, by decide⟩,⟨5237, by decide⟩,⟨5238, by decide⟩,⟨5239, by decide⟩,⟨5240, by decide⟩,⟨5241, by decide⟩,⟨5242, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 5115 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 5115 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_05115
