import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40227`: IDs 40227 … 40354

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40227 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40227
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40227, by decide⟩,⟨40228, by decide⟩,⟨40229, by decide⟩,⟨40230, by decide⟩,⟨40231, by decide⟩,⟨40232, by decide⟩,⟨40233, by decide⟩,⟨40234, by decide⟩,⟨40235, by decide⟩,⟨40236, by decide⟩,⟨40237, by decide⟩,⟨40238, by decide⟩,⟨40239, by decide⟩,⟨40240, by decide⟩,⟨40241, by decide⟩,⟨40242, by decide⟩]
def part1 : List (Fin 77381) := [⟨40243, by decide⟩,⟨40244, by decide⟩,⟨40245, by decide⟩,⟨40246, by decide⟩,⟨40247, by decide⟩,⟨40248, by decide⟩,⟨40249, by decide⟩,⟨40250, by decide⟩,⟨40251, by decide⟩,⟨40252, by decide⟩,⟨40253, by decide⟩,⟨40254, by decide⟩,⟨40255, by decide⟩,⟨40256, by decide⟩,⟨40257, by decide⟩,⟨40258, by decide⟩]
def part2 : List (Fin 77381) := [⟨40259, by decide⟩,⟨40260, by decide⟩,⟨40261, by decide⟩,⟨40262, by decide⟩,⟨40263, by decide⟩,⟨40264, by decide⟩,⟨40265, by decide⟩,⟨40266, by decide⟩,⟨40267, by decide⟩,⟨40268, by decide⟩,⟨40269, by decide⟩,⟨40270, by decide⟩,⟨40271, by decide⟩,⟨40272, by decide⟩,⟨40273, by decide⟩,⟨40274, by decide⟩]
def part3 : List (Fin 77381) := [⟨40275, by decide⟩,⟨40276, by decide⟩,⟨40277, by decide⟩,⟨40278, by decide⟩,⟨40279, by decide⟩,⟨40280, by decide⟩,⟨40281, by decide⟩,⟨40282, by decide⟩,⟨40283, by decide⟩,⟨40284, by decide⟩,⟨40285, by decide⟩,⟨40286, by decide⟩,⟨40287, by decide⟩,⟨40288, by decide⟩,⟨40289, by decide⟩,⟨40290, by decide⟩]
def part4 : List (Fin 77381) := [⟨40291, by decide⟩,⟨40292, by decide⟩,⟨40293, by decide⟩,⟨40294, by decide⟩,⟨40295, by decide⟩,⟨40296, by decide⟩,⟨40297, by decide⟩,⟨40298, by decide⟩,⟨40299, by decide⟩,⟨40300, by decide⟩,⟨40301, by decide⟩,⟨40302, by decide⟩,⟨40303, by decide⟩,⟨40304, by decide⟩,⟨40305, by decide⟩,⟨40306, by decide⟩]
def part5 : List (Fin 77381) := [⟨40307, by decide⟩,⟨40308, by decide⟩,⟨40309, by decide⟩,⟨40310, by decide⟩,⟨40311, by decide⟩,⟨40312, by decide⟩,⟨40313, by decide⟩,⟨40314, by decide⟩,⟨40315, by decide⟩,⟨40316, by decide⟩,⟨40317, by decide⟩,⟨40318, by decide⟩,⟨40319, by decide⟩,⟨40320, by decide⟩,⟨40321, by decide⟩,⟨40322, by decide⟩]
def part6 : List (Fin 77381) := [⟨40323, by decide⟩,⟨40324, by decide⟩,⟨40325, by decide⟩,⟨40326, by decide⟩,⟨40327, by decide⟩,⟨40328, by decide⟩,⟨40329, by decide⟩,⟨40330, by decide⟩,⟨40331, by decide⟩,⟨40332, by decide⟩,⟨40333, by decide⟩,⟨40334, by decide⟩,⟨40335, by decide⟩,⟨40336, by decide⟩,⟨40337, by decide⟩,⟨40338, by decide⟩]
def part7 : List (Fin 77381) := [⟨40339, by decide⟩,⟨40340, by decide⟩,⟨40341, by decide⟩,⟨40342, by decide⟩,⟨40343, by decide⟩,⟨40344, by decide⟩,⟨40345, by decide⟩,⟨40346, by decide⟩,⟨40347, by decide⟩,⟨40348, by decide⟩,⟨40349, by decide⟩,⟨40350, by decide⟩,⟨40351, by decide⟩,⟨40352, by decide⟩,⟨40353, by decide⟩,⟨40354, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40227 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40227 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40227
