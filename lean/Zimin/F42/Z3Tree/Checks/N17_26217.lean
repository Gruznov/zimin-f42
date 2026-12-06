import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26217`: IDs 26217 … 26344

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26217 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26217
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26217, by decide⟩,⟨26218, by decide⟩,⟨26219, by decide⟩,⟨26220, by decide⟩,⟨26221, by decide⟩,⟨26222, by decide⟩,⟨26223, by decide⟩,⟨26224, by decide⟩,⟨26225, by decide⟩,⟨26226, by decide⟩,⟨26227, by decide⟩,⟨26228, by decide⟩,⟨26229, by decide⟩,⟨26230, by decide⟩,⟨26231, by decide⟩,⟨26232, by decide⟩]
def part1 : List (Fin 77381) := [⟨26233, by decide⟩,⟨26234, by decide⟩,⟨26235, by decide⟩,⟨26236, by decide⟩,⟨26237, by decide⟩,⟨26238, by decide⟩,⟨26239, by decide⟩,⟨26240, by decide⟩,⟨26241, by decide⟩,⟨26242, by decide⟩,⟨26243, by decide⟩,⟨26244, by decide⟩,⟨26245, by decide⟩,⟨26246, by decide⟩,⟨26247, by decide⟩,⟨26248, by decide⟩]
def part2 : List (Fin 77381) := [⟨26249, by decide⟩,⟨26250, by decide⟩,⟨26251, by decide⟩,⟨26252, by decide⟩,⟨26253, by decide⟩,⟨26254, by decide⟩,⟨26255, by decide⟩,⟨26256, by decide⟩,⟨26257, by decide⟩,⟨26258, by decide⟩,⟨26259, by decide⟩,⟨26260, by decide⟩,⟨26261, by decide⟩,⟨26262, by decide⟩,⟨26263, by decide⟩,⟨26264, by decide⟩]
def part3 : List (Fin 77381) := [⟨26265, by decide⟩,⟨26266, by decide⟩,⟨26267, by decide⟩,⟨26268, by decide⟩,⟨26269, by decide⟩,⟨26270, by decide⟩,⟨26271, by decide⟩,⟨26272, by decide⟩,⟨26273, by decide⟩,⟨26274, by decide⟩,⟨26275, by decide⟩,⟨26276, by decide⟩,⟨26277, by decide⟩,⟨26278, by decide⟩,⟨26279, by decide⟩,⟨26280, by decide⟩]
def part4 : List (Fin 77381) := [⟨26281, by decide⟩,⟨26282, by decide⟩,⟨26283, by decide⟩,⟨26284, by decide⟩,⟨26285, by decide⟩,⟨26286, by decide⟩,⟨26287, by decide⟩,⟨26288, by decide⟩,⟨26289, by decide⟩,⟨26290, by decide⟩,⟨26291, by decide⟩,⟨26292, by decide⟩,⟨26293, by decide⟩,⟨26294, by decide⟩,⟨26295, by decide⟩,⟨26296, by decide⟩]
def part5 : List (Fin 77381) := [⟨26297, by decide⟩,⟨26298, by decide⟩,⟨26299, by decide⟩,⟨26300, by decide⟩,⟨26301, by decide⟩,⟨26302, by decide⟩,⟨26303, by decide⟩,⟨26304, by decide⟩,⟨26305, by decide⟩,⟨26306, by decide⟩,⟨26307, by decide⟩,⟨26308, by decide⟩,⟨26309, by decide⟩,⟨26310, by decide⟩,⟨26311, by decide⟩,⟨26312, by decide⟩]
def part6 : List (Fin 77381) := [⟨26313, by decide⟩,⟨26314, by decide⟩,⟨26315, by decide⟩,⟨26316, by decide⟩,⟨26317, by decide⟩,⟨26318, by decide⟩,⟨26319, by decide⟩,⟨26320, by decide⟩,⟨26321, by decide⟩,⟨26322, by decide⟩,⟨26323, by decide⟩,⟨26324, by decide⟩,⟨26325, by decide⟩,⟨26326, by decide⟩,⟨26327, by decide⟩,⟨26328, by decide⟩]
def part7 : List (Fin 77381) := [⟨26329, by decide⟩,⟨26330, by decide⟩,⟨26331, by decide⟩,⟨26332, by decide⟩,⟨26333, by decide⟩,⟨26334, by decide⟩,⟨26335, by decide⟩,⟨26336, by decide⟩,⟨26337, by decide⟩,⟨26338, by decide⟩,⟨26339, by decide⟩,⟨26340, by decide⟩,⟨26341, by decide⟩,⟨26342, by decide⟩,⟨26343, by decide⟩,⟨26344, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26217 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26217 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26217
