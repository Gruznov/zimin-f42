import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39459`: IDs 39459 … 39586

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39459 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39459
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39459, by decide⟩,⟨39460, by decide⟩,⟨39461, by decide⟩,⟨39462, by decide⟩,⟨39463, by decide⟩,⟨39464, by decide⟩,⟨39465, by decide⟩,⟨39466, by decide⟩,⟨39467, by decide⟩,⟨39468, by decide⟩,⟨39469, by decide⟩,⟨39470, by decide⟩,⟨39471, by decide⟩,⟨39472, by decide⟩,⟨39473, by decide⟩,⟨39474, by decide⟩]
def part1 : List (Fin 77381) := [⟨39475, by decide⟩,⟨39476, by decide⟩,⟨39477, by decide⟩,⟨39478, by decide⟩,⟨39479, by decide⟩,⟨39480, by decide⟩,⟨39481, by decide⟩,⟨39482, by decide⟩,⟨39483, by decide⟩,⟨39484, by decide⟩,⟨39485, by decide⟩,⟨39486, by decide⟩,⟨39487, by decide⟩,⟨39488, by decide⟩,⟨39489, by decide⟩,⟨39490, by decide⟩]
def part2 : List (Fin 77381) := [⟨39491, by decide⟩,⟨39492, by decide⟩,⟨39493, by decide⟩,⟨39494, by decide⟩,⟨39495, by decide⟩,⟨39496, by decide⟩,⟨39497, by decide⟩,⟨39498, by decide⟩,⟨39499, by decide⟩,⟨39500, by decide⟩,⟨39501, by decide⟩,⟨39502, by decide⟩,⟨39503, by decide⟩,⟨39504, by decide⟩,⟨39505, by decide⟩,⟨39506, by decide⟩]
def part3 : List (Fin 77381) := [⟨39507, by decide⟩,⟨39508, by decide⟩,⟨39509, by decide⟩,⟨39510, by decide⟩,⟨39511, by decide⟩,⟨39512, by decide⟩,⟨39513, by decide⟩,⟨39514, by decide⟩,⟨39515, by decide⟩,⟨39516, by decide⟩,⟨39517, by decide⟩,⟨39518, by decide⟩,⟨39519, by decide⟩,⟨39520, by decide⟩,⟨39521, by decide⟩,⟨39522, by decide⟩]
def part4 : List (Fin 77381) := [⟨39523, by decide⟩,⟨39524, by decide⟩,⟨39525, by decide⟩,⟨39526, by decide⟩,⟨39527, by decide⟩,⟨39528, by decide⟩,⟨39529, by decide⟩,⟨39530, by decide⟩,⟨39531, by decide⟩,⟨39532, by decide⟩,⟨39533, by decide⟩,⟨39534, by decide⟩,⟨39535, by decide⟩,⟨39536, by decide⟩,⟨39537, by decide⟩,⟨39538, by decide⟩]
def part5 : List (Fin 77381) := [⟨39539, by decide⟩,⟨39540, by decide⟩,⟨39541, by decide⟩,⟨39542, by decide⟩,⟨39543, by decide⟩,⟨39544, by decide⟩,⟨39545, by decide⟩,⟨39546, by decide⟩,⟨39547, by decide⟩,⟨39548, by decide⟩,⟨39549, by decide⟩,⟨39550, by decide⟩,⟨39551, by decide⟩,⟨39552, by decide⟩,⟨39553, by decide⟩,⟨39554, by decide⟩]
def part6 : List (Fin 77381) := [⟨39555, by decide⟩,⟨39556, by decide⟩,⟨39557, by decide⟩,⟨39558, by decide⟩,⟨39559, by decide⟩,⟨39560, by decide⟩,⟨39561, by decide⟩,⟨39562, by decide⟩,⟨39563, by decide⟩,⟨39564, by decide⟩,⟨39565, by decide⟩,⟨39566, by decide⟩,⟨39567, by decide⟩,⟨39568, by decide⟩,⟨39569, by decide⟩,⟨39570, by decide⟩]
def part7 : List (Fin 77381) := [⟨39571, by decide⟩,⟨39572, by decide⟩,⟨39573, by decide⟩,⟨39574, by decide⟩,⟨39575, by decide⟩,⟨39576, by decide⟩,⟨39577, by decide⟩,⟨39578, by decide⟩,⟨39579, by decide⟩,⟨39580, by decide⟩,⟨39581, by decide⟩,⟨39582, by decide⟩,⟨39583, by decide⟩,⟨39584, by decide⟩,⟨39585, by decide⟩,⟨39586, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39459 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39459 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39459
