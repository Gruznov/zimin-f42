import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41251`: IDs 41251 … 41378

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41251 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41251
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41251, by decide⟩,⟨41252, by decide⟩,⟨41253, by decide⟩,⟨41254, by decide⟩,⟨41255, by decide⟩,⟨41256, by decide⟩,⟨41257, by decide⟩,⟨41258, by decide⟩,⟨41259, by decide⟩,⟨41260, by decide⟩,⟨41261, by decide⟩,⟨41262, by decide⟩,⟨41263, by decide⟩,⟨41264, by decide⟩,⟨41265, by decide⟩,⟨41266, by decide⟩]
def part1 : List (Fin 77381) := [⟨41267, by decide⟩,⟨41268, by decide⟩,⟨41269, by decide⟩,⟨41270, by decide⟩,⟨41271, by decide⟩,⟨41272, by decide⟩,⟨41273, by decide⟩,⟨41274, by decide⟩,⟨41275, by decide⟩,⟨41276, by decide⟩,⟨41277, by decide⟩,⟨41278, by decide⟩,⟨41279, by decide⟩,⟨41280, by decide⟩,⟨41281, by decide⟩,⟨41282, by decide⟩]
def part2 : List (Fin 77381) := [⟨41283, by decide⟩,⟨41284, by decide⟩,⟨41285, by decide⟩,⟨41286, by decide⟩,⟨41287, by decide⟩,⟨41288, by decide⟩,⟨41289, by decide⟩,⟨41290, by decide⟩,⟨41291, by decide⟩,⟨41292, by decide⟩,⟨41293, by decide⟩,⟨41294, by decide⟩,⟨41295, by decide⟩,⟨41296, by decide⟩,⟨41297, by decide⟩,⟨41298, by decide⟩]
def part3 : List (Fin 77381) := [⟨41299, by decide⟩,⟨41300, by decide⟩,⟨41301, by decide⟩,⟨41302, by decide⟩,⟨41303, by decide⟩,⟨41304, by decide⟩,⟨41305, by decide⟩,⟨41306, by decide⟩,⟨41307, by decide⟩,⟨41308, by decide⟩,⟨41309, by decide⟩,⟨41310, by decide⟩,⟨41311, by decide⟩,⟨41312, by decide⟩,⟨41313, by decide⟩,⟨41314, by decide⟩]
def part4 : List (Fin 77381) := [⟨41315, by decide⟩,⟨41316, by decide⟩,⟨41317, by decide⟩,⟨41318, by decide⟩,⟨41319, by decide⟩,⟨41320, by decide⟩,⟨41321, by decide⟩,⟨41322, by decide⟩,⟨41323, by decide⟩,⟨41324, by decide⟩,⟨41325, by decide⟩,⟨41326, by decide⟩,⟨41327, by decide⟩,⟨41328, by decide⟩,⟨41329, by decide⟩,⟨41330, by decide⟩]
def part5 : List (Fin 77381) := [⟨41331, by decide⟩,⟨41332, by decide⟩,⟨41333, by decide⟩,⟨41334, by decide⟩,⟨41335, by decide⟩,⟨41336, by decide⟩,⟨41337, by decide⟩,⟨41338, by decide⟩,⟨41339, by decide⟩,⟨41340, by decide⟩,⟨41341, by decide⟩,⟨41342, by decide⟩,⟨41343, by decide⟩,⟨41344, by decide⟩,⟨41345, by decide⟩,⟨41346, by decide⟩]
def part6 : List (Fin 77381) := [⟨41347, by decide⟩,⟨41348, by decide⟩,⟨41349, by decide⟩,⟨41350, by decide⟩,⟨41351, by decide⟩,⟨41352, by decide⟩,⟨41353, by decide⟩,⟨41354, by decide⟩,⟨41355, by decide⟩,⟨41356, by decide⟩,⟨41357, by decide⟩,⟨41358, by decide⟩,⟨41359, by decide⟩,⟨41360, by decide⟩,⟨41361, by decide⟩,⟨41362, by decide⟩]
def part7 : List (Fin 77381) := [⟨41363, by decide⟩,⟨41364, by decide⟩,⟨41365, by decide⟩,⟨41366, by decide⟩,⟨41367, by decide⟩,⟨41368, by decide⟩,⟨41369, by decide⟩,⟨41370, by decide⟩,⟨41371, by decide⟩,⟨41372, by decide⟩,⟨41373, by decide⟩,⟨41374, by decide⟩,⟨41375, by decide⟩,⟨41376, by decide⟩,⟨41377, by decide⟩,⟨41378, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41251 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41251 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41251
