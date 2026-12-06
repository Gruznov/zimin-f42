import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33377`: IDs 33377 … 33504

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33377 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33377
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33377, by decide⟩,⟨33378, by decide⟩,⟨33379, by decide⟩,⟨33380, by decide⟩,⟨33381, by decide⟩,⟨33382, by decide⟩,⟨33383, by decide⟩,⟨33384, by decide⟩,⟨33385, by decide⟩,⟨33386, by decide⟩,⟨33387, by decide⟩,⟨33388, by decide⟩,⟨33389, by decide⟩,⟨33390, by decide⟩,⟨33391, by decide⟩,⟨33392, by decide⟩]
def part1 : List (Fin 77381) := [⟨33393, by decide⟩,⟨33394, by decide⟩,⟨33395, by decide⟩,⟨33396, by decide⟩,⟨33397, by decide⟩,⟨33398, by decide⟩,⟨33399, by decide⟩,⟨33400, by decide⟩,⟨33401, by decide⟩,⟨33402, by decide⟩,⟨33403, by decide⟩,⟨33404, by decide⟩,⟨33405, by decide⟩,⟨33406, by decide⟩,⟨33407, by decide⟩,⟨33408, by decide⟩]
def part2 : List (Fin 77381) := [⟨33409, by decide⟩,⟨33410, by decide⟩,⟨33411, by decide⟩,⟨33412, by decide⟩,⟨33413, by decide⟩,⟨33414, by decide⟩,⟨33415, by decide⟩,⟨33416, by decide⟩,⟨33417, by decide⟩,⟨33418, by decide⟩,⟨33419, by decide⟩,⟨33420, by decide⟩,⟨33421, by decide⟩,⟨33422, by decide⟩,⟨33423, by decide⟩,⟨33424, by decide⟩]
def part3 : List (Fin 77381) := [⟨33425, by decide⟩,⟨33426, by decide⟩,⟨33427, by decide⟩,⟨33428, by decide⟩,⟨33429, by decide⟩,⟨33430, by decide⟩,⟨33431, by decide⟩,⟨33432, by decide⟩,⟨33433, by decide⟩,⟨33434, by decide⟩,⟨33435, by decide⟩,⟨33436, by decide⟩,⟨33437, by decide⟩,⟨33438, by decide⟩,⟨33439, by decide⟩,⟨33440, by decide⟩]
def part4 : List (Fin 77381) := [⟨33441, by decide⟩,⟨33442, by decide⟩,⟨33443, by decide⟩,⟨33444, by decide⟩,⟨33445, by decide⟩,⟨33446, by decide⟩,⟨33447, by decide⟩,⟨33448, by decide⟩,⟨33449, by decide⟩,⟨33450, by decide⟩,⟨33451, by decide⟩,⟨33452, by decide⟩,⟨33453, by decide⟩,⟨33454, by decide⟩,⟨33455, by decide⟩,⟨33456, by decide⟩]
def part5 : List (Fin 77381) := [⟨33457, by decide⟩,⟨33458, by decide⟩,⟨33459, by decide⟩,⟨33460, by decide⟩,⟨33461, by decide⟩,⟨33462, by decide⟩,⟨33463, by decide⟩,⟨33464, by decide⟩,⟨33465, by decide⟩,⟨33466, by decide⟩,⟨33467, by decide⟩,⟨33468, by decide⟩,⟨33469, by decide⟩,⟨33470, by decide⟩,⟨33471, by decide⟩,⟨33472, by decide⟩]
def part6 : List (Fin 77381) := [⟨33473, by decide⟩,⟨33474, by decide⟩,⟨33475, by decide⟩,⟨33476, by decide⟩,⟨33477, by decide⟩,⟨33478, by decide⟩,⟨33479, by decide⟩,⟨33480, by decide⟩,⟨33481, by decide⟩,⟨33482, by decide⟩,⟨33483, by decide⟩,⟨33484, by decide⟩,⟨33485, by decide⟩,⟨33486, by decide⟩,⟨33487, by decide⟩,⟨33488, by decide⟩]
def part7 : List (Fin 77381) := [⟨33489, by decide⟩,⟨33490, by decide⟩,⟨33491, by decide⟩,⟨33492, by decide⟩,⟨33493, by decide⟩,⟨33494, by decide⟩,⟨33495, by decide⟩,⟨33496, by decide⟩,⟨33497, by decide⟩,⟨33498, by decide⟩,⟨33499, by decide⟩,⟨33500, by decide⟩,⟨33501, by decide⟩,⟨33502, by decide⟩,⟨33503, by decide⟩,⟨33504, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33377 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33377 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33377
