import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48339`: IDs 48339 … 48466

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48339 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48339
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48339, by decide⟩,⟨48340, by decide⟩,⟨48341, by decide⟩,⟨48342, by decide⟩,⟨48343, by decide⟩,⟨48344, by decide⟩,⟨48345, by decide⟩,⟨48346, by decide⟩,⟨48347, by decide⟩,⟨48348, by decide⟩,⟨48349, by decide⟩,⟨48350, by decide⟩,⟨48351, by decide⟩,⟨48352, by decide⟩,⟨48353, by decide⟩,⟨48354, by decide⟩]
def part1 : List (Fin 77381) := [⟨48355, by decide⟩,⟨48356, by decide⟩,⟨48357, by decide⟩,⟨48358, by decide⟩,⟨48359, by decide⟩,⟨48360, by decide⟩,⟨48361, by decide⟩,⟨48362, by decide⟩,⟨48363, by decide⟩,⟨48364, by decide⟩,⟨48365, by decide⟩,⟨48366, by decide⟩,⟨48367, by decide⟩,⟨48368, by decide⟩,⟨48369, by decide⟩,⟨48370, by decide⟩]
def part2 : List (Fin 77381) := [⟨48371, by decide⟩,⟨48372, by decide⟩,⟨48373, by decide⟩,⟨48374, by decide⟩,⟨48375, by decide⟩,⟨48376, by decide⟩,⟨48377, by decide⟩,⟨48378, by decide⟩,⟨48379, by decide⟩,⟨48380, by decide⟩,⟨48381, by decide⟩,⟨48382, by decide⟩,⟨48383, by decide⟩,⟨48384, by decide⟩,⟨48385, by decide⟩,⟨48386, by decide⟩]
def part3 : List (Fin 77381) := [⟨48387, by decide⟩,⟨48388, by decide⟩,⟨48389, by decide⟩,⟨48390, by decide⟩,⟨48391, by decide⟩,⟨48392, by decide⟩,⟨48393, by decide⟩,⟨48394, by decide⟩,⟨48395, by decide⟩,⟨48396, by decide⟩,⟨48397, by decide⟩,⟨48398, by decide⟩,⟨48399, by decide⟩,⟨48400, by decide⟩,⟨48401, by decide⟩,⟨48402, by decide⟩]
def part4 : List (Fin 77381) := [⟨48403, by decide⟩,⟨48404, by decide⟩,⟨48405, by decide⟩,⟨48406, by decide⟩,⟨48407, by decide⟩,⟨48408, by decide⟩,⟨48409, by decide⟩,⟨48410, by decide⟩,⟨48411, by decide⟩,⟨48412, by decide⟩,⟨48413, by decide⟩,⟨48414, by decide⟩,⟨48415, by decide⟩,⟨48416, by decide⟩,⟨48417, by decide⟩,⟨48418, by decide⟩]
def part5 : List (Fin 77381) := [⟨48419, by decide⟩,⟨48420, by decide⟩,⟨48421, by decide⟩,⟨48422, by decide⟩,⟨48423, by decide⟩,⟨48424, by decide⟩,⟨48425, by decide⟩,⟨48426, by decide⟩,⟨48427, by decide⟩,⟨48428, by decide⟩,⟨48429, by decide⟩,⟨48430, by decide⟩,⟨48431, by decide⟩,⟨48432, by decide⟩,⟨48433, by decide⟩,⟨48434, by decide⟩]
def part6 : List (Fin 77381) := [⟨48435, by decide⟩,⟨48436, by decide⟩,⟨48437, by decide⟩,⟨48438, by decide⟩,⟨48439, by decide⟩,⟨48440, by decide⟩,⟨48441, by decide⟩,⟨48442, by decide⟩,⟨48443, by decide⟩,⟨48444, by decide⟩,⟨48445, by decide⟩,⟨48446, by decide⟩,⟨48447, by decide⟩,⟨48448, by decide⟩,⟨48449, by decide⟩,⟨48450, by decide⟩]
def part7 : List (Fin 77381) := [⟨48451, by decide⟩,⟨48452, by decide⟩,⟨48453, by decide⟩,⟨48454, by decide⟩,⟨48455, by decide⟩,⟨48456, by decide⟩,⟨48457, by decide⟩,⟨48458, by decide⟩,⟨48459, by decide⟩,⟨48460, by decide⟩,⟨48461, by decide⟩,⟨48462, by decide⟩,⟨48463, by decide⟩,⟨48464, by decide⟩,⟨48465, by decide⟩,⟨48466, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48339 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48339 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48339
