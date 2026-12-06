import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_15371`: IDs 15371 … 15498

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 15371 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_15371
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨15371, by decide⟩,⟨15372, by decide⟩,⟨15373, by decide⟩,⟨15374, by decide⟩,⟨15375, by decide⟩,⟨15376, by decide⟩,⟨15377, by decide⟩,⟨15378, by decide⟩,⟨15379, by decide⟩,⟨15380, by decide⟩,⟨15381, by decide⟩,⟨15382, by decide⟩,⟨15383, by decide⟩,⟨15384, by decide⟩,⟨15385, by decide⟩,⟨15386, by decide⟩]
def part1 : List (Fin 77381) := [⟨15387, by decide⟩,⟨15388, by decide⟩,⟨15389, by decide⟩,⟨15390, by decide⟩,⟨15391, by decide⟩,⟨15392, by decide⟩,⟨15393, by decide⟩,⟨15394, by decide⟩,⟨15395, by decide⟩,⟨15396, by decide⟩,⟨15397, by decide⟩,⟨15398, by decide⟩,⟨15399, by decide⟩,⟨15400, by decide⟩,⟨15401, by decide⟩,⟨15402, by decide⟩]
def part2 : List (Fin 77381) := [⟨15403, by decide⟩,⟨15404, by decide⟩,⟨15405, by decide⟩,⟨15406, by decide⟩,⟨15407, by decide⟩,⟨15408, by decide⟩,⟨15409, by decide⟩,⟨15410, by decide⟩,⟨15411, by decide⟩,⟨15412, by decide⟩,⟨15413, by decide⟩,⟨15414, by decide⟩,⟨15415, by decide⟩,⟨15416, by decide⟩,⟨15417, by decide⟩,⟨15418, by decide⟩]
def part3 : List (Fin 77381) := [⟨15419, by decide⟩,⟨15420, by decide⟩,⟨15421, by decide⟩,⟨15422, by decide⟩,⟨15423, by decide⟩,⟨15424, by decide⟩,⟨15425, by decide⟩,⟨15426, by decide⟩,⟨15427, by decide⟩,⟨15428, by decide⟩,⟨15429, by decide⟩,⟨15430, by decide⟩,⟨15431, by decide⟩,⟨15432, by decide⟩,⟨15433, by decide⟩,⟨15434, by decide⟩]
def part4 : List (Fin 77381) := [⟨15435, by decide⟩,⟨15436, by decide⟩,⟨15437, by decide⟩,⟨15438, by decide⟩,⟨15439, by decide⟩,⟨15440, by decide⟩,⟨15441, by decide⟩,⟨15442, by decide⟩,⟨15443, by decide⟩,⟨15444, by decide⟩,⟨15445, by decide⟩,⟨15446, by decide⟩,⟨15447, by decide⟩,⟨15448, by decide⟩,⟨15449, by decide⟩,⟨15450, by decide⟩]
def part5 : List (Fin 77381) := [⟨15451, by decide⟩,⟨15452, by decide⟩,⟨15453, by decide⟩,⟨15454, by decide⟩,⟨15455, by decide⟩,⟨15456, by decide⟩,⟨15457, by decide⟩,⟨15458, by decide⟩,⟨15459, by decide⟩,⟨15460, by decide⟩,⟨15461, by decide⟩,⟨15462, by decide⟩,⟨15463, by decide⟩,⟨15464, by decide⟩,⟨15465, by decide⟩,⟨15466, by decide⟩]
def part6 : List (Fin 77381) := [⟨15467, by decide⟩,⟨15468, by decide⟩,⟨15469, by decide⟩,⟨15470, by decide⟩,⟨15471, by decide⟩,⟨15472, by decide⟩,⟨15473, by decide⟩,⟨15474, by decide⟩,⟨15475, by decide⟩,⟨15476, by decide⟩,⟨15477, by decide⟩,⟨15478, by decide⟩,⟨15479, by decide⟩,⟨15480, by decide⟩,⟨15481, by decide⟩,⟨15482, by decide⟩]
def part7 : List (Fin 77381) := [⟨15483, by decide⟩,⟨15484, by decide⟩,⟨15485, by decide⟩,⟨15486, by decide⟩,⟨15487, by decide⟩,⟨15488, by decide⟩,⟨15489, by decide⟩,⟨15490, by decide⟩,⟨15491, by decide⟩,⟨15492, by decide⟩,⟨15493, by decide⟩,⟨15494, by decide⟩,⟨15495, by decide⟩,⟨15496, by decide⟩,⟨15497, by decide⟩,⟨15498, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15371 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15371 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_15371
