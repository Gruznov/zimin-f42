import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_22377`: IDs 22377 … 22504

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 22377 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_22377
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨22377, by decide⟩,⟨22378, by decide⟩,⟨22379, by decide⟩,⟨22380, by decide⟩,⟨22381, by decide⟩,⟨22382, by decide⟩,⟨22383, by decide⟩,⟨22384, by decide⟩,⟨22385, by decide⟩,⟨22386, by decide⟩,⟨22387, by decide⟩,⟨22388, by decide⟩,⟨22389, by decide⟩,⟨22390, by decide⟩,⟨22391, by decide⟩,⟨22392, by decide⟩]
def part1 : List (Fin 77381) := [⟨22393, by decide⟩,⟨22394, by decide⟩,⟨22395, by decide⟩,⟨22396, by decide⟩,⟨22397, by decide⟩,⟨22398, by decide⟩,⟨22399, by decide⟩,⟨22400, by decide⟩,⟨22401, by decide⟩,⟨22402, by decide⟩,⟨22403, by decide⟩,⟨22404, by decide⟩,⟨22405, by decide⟩,⟨22406, by decide⟩,⟨22407, by decide⟩,⟨22408, by decide⟩]
def part2 : List (Fin 77381) := [⟨22409, by decide⟩,⟨22410, by decide⟩,⟨22411, by decide⟩,⟨22412, by decide⟩,⟨22413, by decide⟩,⟨22414, by decide⟩,⟨22415, by decide⟩,⟨22416, by decide⟩,⟨22417, by decide⟩,⟨22418, by decide⟩,⟨22419, by decide⟩,⟨22420, by decide⟩,⟨22421, by decide⟩,⟨22422, by decide⟩,⟨22423, by decide⟩,⟨22424, by decide⟩]
def part3 : List (Fin 77381) := [⟨22425, by decide⟩,⟨22426, by decide⟩,⟨22427, by decide⟩,⟨22428, by decide⟩,⟨22429, by decide⟩,⟨22430, by decide⟩,⟨22431, by decide⟩,⟨22432, by decide⟩,⟨22433, by decide⟩,⟨22434, by decide⟩,⟨22435, by decide⟩,⟨22436, by decide⟩,⟨22437, by decide⟩,⟨22438, by decide⟩,⟨22439, by decide⟩,⟨22440, by decide⟩]
def part4 : List (Fin 77381) := [⟨22441, by decide⟩,⟨22442, by decide⟩,⟨22443, by decide⟩,⟨22444, by decide⟩,⟨22445, by decide⟩,⟨22446, by decide⟩,⟨22447, by decide⟩,⟨22448, by decide⟩,⟨22449, by decide⟩,⟨22450, by decide⟩,⟨22451, by decide⟩,⟨22452, by decide⟩,⟨22453, by decide⟩,⟨22454, by decide⟩,⟨22455, by decide⟩,⟨22456, by decide⟩]
def part5 : List (Fin 77381) := [⟨22457, by decide⟩,⟨22458, by decide⟩,⟨22459, by decide⟩,⟨22460, by decide⟩,⟨22461, by decide⟩,⟨22462, by decide⟩,⟨22463, by decide⟩,⟨22464, by decide⟩,⟨22465, by decide⟩,⟨22466, by decide⟩,⟨22467, by decide⟩,⟨22468, by decide⟩,⟨22469, by decide⟩,⟨22470, by decide⟩,⟨22471, by decide⟩,⟨22472, by decide⟩]
def part6 : List (Fin 77381) := [⟨22473, by decide⟩,⟨22474, by decide⟩,⟨22475, by decide⟩,⟨22476, by decide⟩,⟨22477, by decide⟩,⟨22478, by decide⟩,⟨22479, by decide⟩,⟨22480, by decide⟩,⟨22481, by decide⟩,⟨22482, by decide⟩,⟨22483, by decide⟩,⟨22484, by decide⟩,⟨22485, by decide⟩,⟨22486, by decide⟩,⟨22487, by decide⟩,⟨22488, by decide⟩]
def part7 : List (Fin 77381) := [⟨22489, by decide⟩,⟨22490, by decide⟩,⟨22491, by decide⟩,⟨22492, by decide⟩,⟨22493, by decide⟩,⟨22494, by decide⟩,⟨22495, by decide⟩,⟨22496, by decide⟩,⟨22497, by decide⟩,⟨22498, by decide⟩,⟨22499, by decide⟩,⟨22500, by decide⟩,⟨22501, by decide⟩,⟨22502, by decide⟩,⟨22503, by decide⟩,⟨22504, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 22377 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 22377 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_22377
