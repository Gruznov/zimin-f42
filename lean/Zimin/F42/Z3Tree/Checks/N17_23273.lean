import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23273`: IDs 23273 … 23400

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23273 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23273
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23273, by decide⟩,⟨23274, by decide⟩,⟨23275, by decide⟩,⟨23276, by decide⟩,⟨23277, by decide⟩,⟨23278, by decide⟩,⟨23279, by decide⟩,⟨23280, by decide⟩,⟨23281, by decide⟩,⟨23282, by decide⟩,⟨23283, by decide⟩,⟨23284, by decide⟩,⟨23285, by decide⟩,⟨23286, by decide⟩,⟨23287, by decide⟩,⟨23288, by decide⟩]
def part1 : List (Fin 77381) := [⟨23289, by decide⟩,⟨23290, by decide⟩,⟨23291, by decide⟩,⟨23292, by decide⟩,⟨23293, by decide⟩,⟨23294, by decide⟩,⟨23295, by decide⟩,⟨23296, by decide⟩,⟨23297, by decide⟩,⟨23298, by decide⟩,⟨23299, by decide⟩,⟨23300, by decide⟩,⟨23301, by decide⟩,⟨23302, by decide⟩,⟨23303, by decide⟩,⟨23304, by decide⟩]
def part2 : List (Fin 77381) := [⟨23305, by decide⟩,⟨23306, by decide⟩,⟨23307, by decide⟩,⟨23308, by decide⟩,⟨23309, by decide⟩,⟨23310, by decide⟩,⟨23311, by decide⟩,⟨23312, by decide⟩,⟨23313, by decide⟩,⟨23314, by decide⟩,⟨23315, by decide⟩,⟨23316, by decide⟩,⟨23317, by decide⟩,⟨23318, by decide⟩,⟨23319, by decide⟩,⟨23320, by decide⟩]
def part3 : List (Fin 77381) := [⟨23321, by decide⟩,⟨23322, by decide⟩,⟨23323, by decide⟩,⟨23324, by decide⟩,⟨23325, by decide⟩,⟨23326, by decide⟩,⟨23327, by decide⟩,⟨23328, by decide⟩,⟨23329, by decide⟩,⟨23330, by decide⟩,⟨23331, by decide⟩,⟨23332, by decide⟩,⟨23333, by decide⟩,⟨23334, by decide⟩,⟨23335, by decide⟩,⟨23336, by decide⟩]
def part4 : List (Fin 77381) := [⟨23337, by decide⟩,⟨23338, by decide⟩,⟨23339, by decide⟩,⟨23340, by decide⟩,⟨23341, by decide⟩,⟨23342, by decide⟩,⟨23343, by decide⟩,⟨23344, by decide⟩,⟨23345, by decide⟩,⟨23346, by decide⟩,⟨23347, by decide⟩,⟨23348, by decide⟩,⟨23349, by decide⟩,⟨23350, by decide⟩,⟨23351, by decide⟩,⟨23352, by decide⟩]
def part5 : List (Fin 77381) := [⟨23353, by decide⟩,⟨23354, by decide⟩,⟨23355, by decide⟩,⟨23356, by decide⟩,⟨23357, by decide⟩,⟨23358, by decide⟩,⟨23359, by decide⟩,⟨23360, by decide⟩,⟨23361, by decide⟩,⟨23362, by decide⟩,⟨23363, by decide⟩,⟨23364, by decide⟩,⟨23365, by decide⟩,⟨23366, by decide⟩,⟨23367, by decide⟩,⟨23368, by decide⟩]
def part6 : List (Fin 77381) := [⟨23369, by decide⟩,⟨23370, by decide⟩,⟨23371, by decide⟩,⟨23372, by decide⟩,⟨23373, by decide⟩,⟨23374, by decide⟩,⟨23375, by decide⟩,⟨23376, by decide⟩,⟨23377, by decide⟩,⟨23378, by decide⟩,⟨23379, by decide⟩,⟨23380, by decide⟩,⟨23381, by decide⟩,⟨23382, by decide⟩,⟨23383, by decide⟩,⟨23384, by decide⟩]
def part7 : List (Fin 77381) := [⟨23385, by decide⟩,⟨23386, by decide⟩,⟨23387, by decide⟩,⟨23388, by decide⟩,⟨23389, by decide⟩,⟨23390, by decide⟩,⟨23391, by decide⟩,⟨23392, by decide⟩,⟨23393, by decide⟩,⟨23394, by decide⟩,⟨23395, by decide⟩,⟨23396, by decide⟩,⟨23397, by decide⟩,⟨23398, by decide⟩,⟨23399, by decide⟩,⟨23400, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23273 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23273 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23273
