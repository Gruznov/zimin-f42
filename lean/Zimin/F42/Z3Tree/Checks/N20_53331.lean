import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53331`: IDs 53331 … 53458

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53331 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53331
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53331, by decide⟩,⟨53332, by decide⟩,⟨53333, by decide⟩,⟨53334, by decide⟩,⟨53335, by decide⟩,⟨53336, by decide⟩,⟨53337, by decide⟩,⟨53338, by decide⟩,⟨53339, by decide⟩,⟨53340, by decide⟩,⟨53341, by decide⟩,⟨53342, by decide⟩,⟨53343, by decide⟩,⟨53344, by decide⟩,⟨53345, by decide⟩,⟨53346, by decide⟩]
def part1 : List (Fin 77381) := [⟨53347, by decide⟩,⟨53348, by decide⟩,⟨53349, by decide⟩,⟨53350, by decide⟩,⟨53351, by decide⟩,⟨53352, by decide⟩,⟨53353, by decide⟩,⟨53354, by decide⟩,⟨53355, by decide⟩,⟨53356, by decide⟩,⟨53357, by decide⟩,⟨53358, by decide⟩,⟨53359, by decide⟩,⟨53360, by decide⟩,⟨53361, by decide⟩,⟨53362, by decide⟩]
def part2 : List (Fin 77381) := [⟨53363, by decide⟩,⟨53364, by decide⟩,⟨53365, by decide⟩,⟨53366, by decide⟩,⟨53367, by decide⟩,⟨53368, by decide⟩,⟨53369, by decide⟩,⟨53370, by decide⟩,⟨53371, by decide⟩,⟨53372, by decide⟩,⟨53373, by decide⟩,⟨53374, by decide⟩,⟨53375, by decide⟩,⟨53376, by decide⟩,⟨53377, by decide⟩,⟨53378, by decide⟩]
def part3 : List (Fin 77381) := [⟨53379, by decide⟩,⟨53380, by decide⟩,⟨53381, by decide⟩,⟨53382, by decide⟩,⟨53383, by decide⟩,⟨53384, by decide⟩,⟨53385, by decide⟩,⟨53386, by decide⟩,⟨53387, by decide⟩,⟨53388, by decide⟩,⟨53389, by decide⟩,⟨53390, by decide⟩,⟨53391, by decide⟩,⟨53392, by decide⟩,⟨53393, by decide⟩,⟨53394, by decide⟩]
def part4 : List (Fin 77381) := [⟨53395, by decide⟩,⟨53396, by decide⟩,⟨53397, by decide⟩,⟨53398, by decide⟩,⟨53399, by decide⟩,⟨53400, by decide⟩,⟨53401, by decide⟩,⟨53402, by decide⟩,⟨53403, by decide⟩,⟨53404, by decide⟩,⟨53405, by decide⟩,⟨53406, by decide⟩,⟨53407, by decide⟩,⟨53408, by decide⟩,⟨53409, by decide⟩,⟨53410, by decide⟩]
def part5 : List (Fin 77381) := [⟨53411, by decide⟩,⟨53412, by decide⟩,⟨53413, by decide⟩,⟨53414, by decide⟩,⟨53415, by decide⟩,⟨53416, by decide⟩,⟨53417, by decide⟩,⟨53418, by decide⟩,⟨53419, by decide⟩,⟨53420, by decide⟩,⟨53421, by decide⟩,⟨53422, by decide⟩,⟨53423, by decide⟩,⟨53424, by decide⟩,⟨53425, by decide⟩,⟨53426, by decide⟩]
def part6 : List (Fin 77381) := [⟨53427, by decide⟩,⟨53428, by decide⟩,⟨53429, by decide⟩,⟨53430, by decide⟩,⟨53431, by decide⟩,⟨53432, by decide⟩,⟨53433, by decide⟩,⟨53434, by decide⟩,⟨53435, by decide⟩,⟨53436, by decide⟩,⟨53437, by decide⟩,⟨53438, by decide⟩,⟨53439, by decide⟩,⟨53440, by decide⟩,⟨53441, by decide⟩,⟨53442, by decide⟩]
def part7 : List (Fin 77381) := [⟨53443, by decide⟩,⟨53444, by decide⟩,⟨53445, by decide⟩,⟨53446, by decide⟩,⟨53447, by decide⟩,⟨53448, by decide⟩,⟨53449, by decide⟩,⟨53450, by decide⟩,⟨53451, by decide⟩,⟨53452, by decide⟩,⟨53453, by decide⟩,⟨53454, by decide⟩,⟨53455, by decide⟩,⟨53456, by decide⟩,⟨53457, by decide⟩,⟨53458, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53331 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53331 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53331
