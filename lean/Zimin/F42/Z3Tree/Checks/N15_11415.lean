import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11415`: IDs 11415 … 11542

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11415 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11415
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11415, by decide⟩,⟨11416, by decide⟩,⟨11417, by decide⟩,⟨11418, by decide⟩,⟨11419, by decide⟩,⟨11420, by decide⟩,⟨11421, by decide⟩,⟨11422, by decide⟩,⟨11423, by decide⟩,⟨11424, by decide⟩,⟨11425, by decide⟩,⟨11426, by decide⟩,⟨11427, by decide⟩,⟨11428, by decide⟩,⟨11429, by decide⟩,⟨11430, by decide⟩]
def part1 : List (Fin 77381) := [⟨11431, by decide⟩,⟨11432, by decide⟩,⟨11433, by decide⟩,⟨11434, by decide⟩,⟨11435, by decide⟩,⟨11436, by decide⟩,⟨11437, by decide⟩,⟨11438, by decide⟩,⟨11439, by decide⟩,⟨11440, by decide⟩,⟨11441, by decide⟩,⟨11442, by decide⟩,⟨11443, by decide⟩,⟨11444, by decide⟩,⟨11445, by decide⟩,⟨11446, by decide⟩]
def part2 : List (Fin 77381) := [⟨11447, by decide⟩,⟨11448, by decide⟩,⟨11449, by decide⟩,⟨11450, by decide⟩,⟨11451, by decide⟩,⟨11452, by decide⟩,⟨11453, by decide⟩,⟨11454, by decide⟩,⟨11455, by decide⟩,⟨11456, by decide⟩,⟨11457, by decide⟩,⟨11458, by decide⟩,⟨11459, by decide⟩,⟨11460, by decide⟩,⟨11461, by decide⟩,⟨11462, by decide⟩]
def part3 : List (Fin 77381) := [⟨11463, by decide⟩,⟨11464, by decide⟩,⟨11465, by decide⟩,⟨11466, by decide⟩,⟨11467, by decide⟩,⟨11468, by decide⟩,⟨11469, by decide⟩,⟨11470, by decide⟩,⟨11471, by decide⟩,⟨11472, by decide⟩,⟨11473, by decide⟩,⟨11474, by decide⟩,⟨11475, by decide⟩,⟨11476, by decide⟩,⟨11477, by decide⟩,⟨11478, by decide⟩]
def part4 : List (Fin 77381) := [⟨11479, by decide⟩,⟨11480, by decide⟩,⟨11481, by decide⟩,⟨11482, by decide⟩,⟨11483, by decide⟩,⟨11484, by decide⟩,⟨11485, by decide⟩,⟨11486, by decide⟩,⟨11487, by decide⟩,⟨11488, by decide⟩,⟨11489, by decide⟩,⟨11490, by decide⟩,⟨11491, by decide⟩,⟨11492, by decide⟩,⟨11493, by decide⟩,⟨11494, by decide⟩]
def part5 : List (Fin 77381) := [⟨11495, by decide⟩,⟨11496, by decide⟩,⟨11497, by decide⟩,⟨11498, by decide⟩,⟨11499, by decide⟩,⟨11500, by decide⟩,⟨11501, by decide⟩,⟨11502, by decide⟩,⟨11503, by decide⟩,⟨11504, by decide⟩,⟨11505, by decide⟩,⟨11506, by decide⟩,⟨11507, by decide⟩,⟨11508, by decide⟩,⟨11509, by decide⟩,⟨11510, by decide⟩]
def part6 : List (Fin 77381) := [⟨11511, by decide⟩,⟨11512, by decide⟩,⟨11513, by decide⟩,⟨11514, by decide⟩,⟨11515, by decide⟩,⟨11516, by decide⟩,⟨11517, by decide⟩,⟨11518, by decide⟩,⟨11519, by decide⟩,⟨11520, by decide⟩,⟨11521, by decide⟩,⟨11522, by decide⟩,⟨11523, by decide⟩,⟨11524, by decide⟩,⟨11525, by decide⟩,⟨11526, by decide⟩]
def part7 : List (Fin 77381) := [⟨11527, by decide⟩,⟨11528, by decide⟩,⟨11529, by decide⟩,⟨11530, by decide⟩,⟨11531, by decide⟩,⟨11532, by decide⟩,⟨11533, by decide⟩,⟨11534, by decide⟩,⟨11535, by decide⟩,⟨11536, by decide⟩,⟨11537, by decide⟩,⟨11538, by decide⟩,⟨11539, by decide⟩,⟨11540, by decide⟩,⟨11541, by decide⟩,⟨11542, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11415 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11415 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11415
