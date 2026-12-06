import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61467`: IDs 61467 … 61594

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61467 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61467
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61467, by decide⟩,⟨61468, by decide⟩,⟨61469, by decide⟩,⟨61470, by decide⟩,⟨61471, by decide⟩,⟨61472, by decide⟩,⟨61473, by decide⟩,⟨61474, by decide⟩,⟨61475, by decide⟩,⟨61476, by decide⟩,⟨61477, by decide⟩,⟨61478, by decide⟩,⟨61479, by decide⟩,⟨61480, by decide⟩,⟨61481, by decide⟩,⟨61482, by decide⟩]
def part1 : List (Fin 77381) := [⟨61483, by decide⟩,⟨61484, by decide⟩,⟨61485, by decide⟩,⟨61486, by decide⟩,⟨61487, by decide⟩,⟨61488, by decide⟩,⟨61489, by decide⟩,⟨61490, by decide⟩,⟨61491, by decide⟩,⟨61492, by decide⟩,⟨61493, by decide⟩,⟨61494, by decide⟩,⟨61495, by decide⟩,⟨61496, by decide⟩,⟨61497, by decide⟩,⟨61498, by decide⟩]
def part2 : List (Fin 77381) := [⟨61499, by decide⟩,⟨61500, by decide⟩,⟨61501, by decide⟩,⟨61502, by decide⟩,⟨61503, by decide⟩,⟨61504, by decide⟩,⟨61505, by decide⟩,⟨61506, by decide⟩,⟨61507, by decide⟩,⟨61508, by decide⟩,⟨61509, by decide⟩,⟨61510, by decide⟩,⟨61511, by decide⟩,⟨61512, by decide⟩,⟨61513, by decide⟩,⟨61514, by decide⟩]
def part3 : List (Fin 77381) := [⟨61515, by decide⟩,⟨61516, by decide⟩,⟨61517, by decide⟩,⟨61518, by decide⟩,⟨61519, by decide⟩,⟨61520, by decide⟩,⟨61521, by decide⟩,⟨61522, by decide⟩,⟨61523, by decide⟩,⟨61524, by decide⟩,⟨61525, by decide⟩,⟨61526, by decide⟩,⟨61527, by decide⟩,⟨61528, by decide⟩,⟨61529, by decide⟩,⟨61530, by decide⟩]
def part4 : List (Fin 77381) := [⟨61531, by decide⟩,⟨61532, by decide⟩,⟨61533, by decide⟩,⟨61534, by decide⟩,⟨61535, by decide⟩,⟨61536, by decide⟩,⟨61537, by decide⟩,⟨61538, by decide⟩,⟨61539, by decide⟩,⟨61540, by decide⟩,⟨61541, by decide⟩,⟨61542, by decide⟩,⟨61543, by decide⟩,⟨61544, by decide⟩,⟨61545, by decide⟩,⟨61546, by decide⟩]
def part5 : List (Fin 77381) := [⟨61547, by decide⟩,⟨61548, by decide⟩,⟨61549, by decide⟩,⟨61550, by decide⟩,⟨61551, by decide⟩,⟨61552, by decide⟩,⟨61553, by decide⟩,⟨61554, by decide⟩,⟨61555, by decide⟩,⟨61556, by decide⟩,⟨61557, by decide⟩,⟨61558, by decide⟩,⟨61559, by decide⟩,⟨61560, by decide⟩,⟨61561, by decide⟩,⟨61562, by decide⟩]
def part6 : List (Fin 77381) := [⟨61563, by decide⟩,⟨61564, by decide⟩,⟨61565, by decide⟩,⟨61566, by decide⟩,⟨61567, by decide⟩,⟨61568, by decide⟩,⟨61569, by decide⟩,⟨61570, by decide⟩,⟨61571, by decide⟩,⟨61572, by decide⟩,⟨61573, by decide⟩,⟨61574, by decide⟩,⟨61575, by decide⟩,⟨61576, by decide⟩,⟨61577, by decide⟩,⟨61578, by decide⟩]
def part7 : List (Fin 77381) := [⟨61579, by decide⟩,⟨61580, by decide⟩,⟨61581, by decide⟩,⟨61582, by decide⟩,⟨61583, by decide⟩,⟨61584, by decide⟩,⟨61585, by decide⟩,⟨61586, by decide⟩,⟨61587, by decide⟩,⟨61588, by decide⟩,⟨61589, by decide⟩,⟨61590, by decide⟩,⟨61591, by decide⟩,⟨61592, by decide⟩,⟨61593, by decide⟩,⟨61594, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61467 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61467 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61467
