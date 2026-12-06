import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28393`: IDs 28393 … 28520

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28393 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28393
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28393, by decide⟩,⟨28394, by decide⟩,⟨28395, by decide⟩,⟨28396, by decide⟩,⟨28397, by decide⟩,⟨28398, by decide⟩,⟨28399, by decide⟩,⟨28400, by decide⟩,⟨28401, by decide⟩,⟨28402, by decide⟩,⟨28403, by decide⟩,⟨28404, by decide⟩,⟨28405, by decide⟩,⟨28406, by decide⟩,⟨28407, by decide⟩,⟨28408, by decide⟩]
def part1 : List (Fin 77381) := [⟨28409, by decide⟩,⟨28410, by decide⟩,⟨28411, by decide⟩,⟨28412, by decide⟩,⟨28413, by decide⟩,⟨28414, by decide⟩,⟨28415, by decide⟩,⟨28416, by decide⟩,⟨28417, by decide⟩,⟨28418, by decide⟩,⟨28419, by decide⟩,⟨28420, by decide⟩,⟨28421, by decide⟩,⟨28422, by decide⟩,⟨28423, by decide⟩,⟨28424, by decide⟩]
def part2 : List (Fin 77381) := [⟨28425, by decide⟩,⟨28426, by decide⟩,⟨28427, by decide⟩,⟨28428, by decide⟩,⟨28429, by decide⟩,⟨28430, by decide⟩,⟨28431, by decide⟩,⟨28432, by decide⟩,⟨28433, by decide⟩,⟨28434, by decide⟩,⟨28435, by decide⟩,⟨28436, by decide⟩,⟨28437, by decide⟩,⟨28438, by decide⟩,⟨28439, by decide⟩,⟨28440, by decide⟩]
def part3 : List (Fin 77381) := [⟨28441, by decide⟩,⟨28442, by decide⟩,⟨28443, by decide⟩,⟨28444, by decide⟩,⟨28445, by decide⟩,⟨28446, by decide⟩,⟨28447, by decide⟩,⟨28448, by decide⟩,⟨28449, by decide⟩,⟨28450, by decide⟩,⟨28451, by decide⟩,⟨28452, by decide⟩,⟨28453, by decide⟩,⟨28454, by decide⟩,⟨28455, by decide⟩,⟨28456, by decide⟩]
def part4 : List (Fin 77381) := [⟨28457, by decide⟩,⟨28458, by decide⟩,⟨28459, by decide⟩,⟨28460, by decide⟩,⟨28461, by decide⟩,⟨28462, by decide⟩,⟨28463, by decide⟩,⟨28464, by decide⟩,⟨28465, by decide⟩,⟨28466, by decide⟩,⟨28467, by decide⟩,⟨28468, by decide⟩,⟨28469, by decide⟩,⟨28470, by decide⟩,⟨28471, by decide⟩,⟨28472, by decide⟩]
def part5 : List (Fin 77381) := [⟨28473, by decide⟩,⟨28474, by decide⟩,⟨28475, by decide⟩,⟨28476, by decide⟩,⟨28477, by decide⟩,⟨28478, by decide⟩,⟨28479, by decide⟩,⟨28480, by decide⟩,⟨28481, by decide⟩,⟨28482, by decide⟩,⟨28483, by decide⟩,⟨28484, by decide⟩,⟨28485, by decide⟩,⟨28486, by decide⟩,⟨28487, by decide⟩,⟨28488, by decide⟩]
def part6 : List (Fin 77381) := [⟨28489, by decide⟩,⟨28490, by decide⟩,⟨28491, by decide⟩,⟨28492, by decide⟩,⟨28493, by decide⟩,⟨28494, by decide⟩,⟨28495, by decide⟩,⟨28496, by decide⟩,⟨28497, by decide⟩,⟨28498, by decide⟩,⟨28499, by decide⟩,⟨28500, by decide⟩,⟨28501, by decide⟩,⟨28502, by decide⟩,⟨28503, by decide⟩,⟨28504, by decide⟩]
def part7 : List (Fin 77381) := [⟨28505, by decide⟩,⟨28506, by decide⟩,⟨28507, by decide⟩,⟨28508, by decide⟩,⟨28509, by decide⟩,⟨28510, by decide⟩,⟨28511, by decide⟩,⟨28512, by decide⟩,⟨28513, by decide⟩,⟨28514, by decide⟩,⟨28515, by decide⟩,⟨28516, by decide⟩,⟨28517, by decide⟩,⟨28518, by decide⟩,⟨28519, by decide⟩,⟨28520, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28393 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28393 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28393
