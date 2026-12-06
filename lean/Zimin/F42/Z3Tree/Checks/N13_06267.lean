import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N13_06267`: IDs 6267 … 6394

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 6267 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N13_06267
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨6267, by decide⟩,⟨6268, by decide⟩,⟨6269, by decide⟩,⟨6270, by decide⟩,⟨6271, by decide⟩,⟨6272, by decide⟩,⟨6273, by decide⟩,⟨6274, by decide⟩,⟨6275, by decide⟩,⟨6276, by decide⟩,⟨6277, by decide⟩,⟨6278, by decide⟩,⟨6279, by decide⟩,⟨6280, by decide⟩,⟨6281, by decide⟩,⟨6282, by decide⟩]
def part1 : List (Fin 77381) := [⟨6283, by decide⟩,⟨6284, by decide⟩,⟨6285, by decide⟩,⟨6286, by decide⟩,⟨6287, by decide⟩,⟨6288, by decide⟩,⟨6289, by decide⟩,⟨6290, by decide⟩,⟨6291, by decide⟩,⟨6292, by decide⟩,⟨6293, by decide⟩,⟨6294, by decide⟩,⟨6295, by decide⟩,⟨6296, by decide⟩,⟨6297, by decide⟩,⟨6298, by decide⟩]
def part2 : List (Fin 77381) := [⟨6299, by decide⟩,⟨6300, by decide⟩,⟨6301, by decide⟩,⟨6302, by decide⟩,⟨6303, by decide⟩,⟨6304, by decide⟩,⟨6305, by decide⟩,⟨6306, by decide⟩,⟨6307, by decide⟩,⟨6308, by decide⟩,⟨6309, by decide⟩,⟨6310, by decide⟩,⟨6311, by decide⟩,⟨6312, by decide⟩,⟨6313, by decide⟩,⟨6314, by decide⟩]
def part3 : List (Fin 77381) := [⟨6315, by decide⟩,⟨6316, by decide⟩,⟨6317, by decide⟩,⟨6318, by decide⟩,⟨6319, by decide⟩,⟨6320, by decide⟩,⟨6321, by decide⟩,⟨6322, by decide⟩,⟨6323, by decide⟩,⟨6324, by decide⟩,⟨6325, by decide⟩,⟨6326, by decide⟩,⟨6327, by decide⟩,⟨6328, by decide⟩,⟨6329, by decide⟩,⟨6330, by decide⟩]
def part4 : List (Fin 77381) := [⟨6331, by decide⟩,⟨6332, by decide⟩,⟨6333, by decide⟩,⟨6334, by decide⟩,⟨6335, by decide⟩,⟨6336, by decide⟩,⟨6337, by decide⟩,⟨6338, by decide⟩,⟨6339, by decide⟩,⟨6340, by decide⟩,⟨6341, by decide⟩,⟨6342, by decide⟩,⟨6343, by decide⟩,⟨6344, by decide⟩,⟨6345, by decide⟩,⟨6346, by decide⟩]
def part5 : List (Fin 77381) := [⟨6347, by decide⟩,⟨6348, by decide⟩,⟨6349, by decide⟩,⟨6350, by decide⟩,⟨6351, by decide⟩,⟨6352, by decide⟩,⟨6353, by decide⟩,⟨6354, by decide⟩,⟨6355, by decide⟩,⟨6356, by decide⟩,⟨6357, by decide⟩,⟨6358, by decide⟩,⟨6359, by decide⟩,⟨6360, by decide⟩,⟨6361, by decide⟩,⟨6362, by decide⟩]
def part6 : List (Fin 77381) := [⟨6363, by decide⟩,⟨6364, by decide⟩,⟨6365, by decide⟩,⟨6366, by decide⟩,⟨6367, by decide⟩,⟨6368, by decide⟩,⟨6369, by decide⟩,⟨6370, by decide⟩,⟨6371, by decide⟩,⟨6372, by decide⟩,⟨6373, by decide⟩,⟨6374, by decide⟩,⟨6375, by decide⟩,⟨6376, by decide⟩,⟨6377, by decide⟩,⟨6378, by decide⟩]
def part7 : List (Fin 77381) := [⟨6379, by decide⟩,⟨6380, by decide⟩,⟨6381, by decide⟩,⟨6382, by decide⟩,⟨6383, by decide⟩,⟨6384, by decide⟩,⟨6385, by decide⟩,⟨6386, by decide⟩,⟨6387, by decide⟩,⟨6388, by decide⟩,⟨6389, by decide⟩,⟨6390, by decide⟩,⟨6391, by decide⟩,⟨6392, by decide⟩,⟨6393, by decide⟩,⟨6394, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 6267 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 6267 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N13_06267
