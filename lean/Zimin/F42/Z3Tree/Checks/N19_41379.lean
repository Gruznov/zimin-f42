import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41379`: IDs 41379 … 41506

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41379 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41379
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41379, by decide⟩,⟨41380, by decide⟩,⟨41381, by decide⟩,⟨41382, by decide⟩,⟨41383, by decide⟩,⟨41384, by decide⟩,⟨41385, by decide⟩,⟨41386, by decide⟩,⟨41387, by decide⟩,⟨41388, by decide⟩,⟨41389, by decide⟩,⟨41390, by decide⟩,⟨41391, by decide⟩,⟨41392, by decide⟩,⟨41393, by decide⟩,⟨41394, by decide⟩]
def part1 : List (Fin 77381) := [⟨41395, by decide⟩,⟨41396, by decide⟩,⟨41397, by decide⟩,⟨41398, by decide⟩,⟨41399, by decide⟩,⟨41400, by decide⟩,⟨41401, by decide⟩,⟨41402, by decide⟩,⟨41403, by decide⟩,⟨41404, by decide⟩,⟨41405, by decide⟩,⟨41406, by decide⟩,⟨41407, by decide⟩,⟨41408, by decide⟩,⟨41409, by decide⟩,⟨41410, by decide⟩]
def part2 : List (Fin 77381) := [⟨41411, by decide⟩,⟨41412, by decide⟩,⟨41413, by decide⟩,⟨41414, by decide⟩,⟨41415, by decide⟩,⟨41416, by decide⟩,⟨41417, by decide⟩,⟨41418, by decide⟩,⟨41419, by decide⟩,⟨41420, by decide⟩,⟨41421, by decide⟩,⟨41422, by decide⟩,⟨41423, by decide⟩,⟨41424, by decide⟩,⟨41425, by decide⟩,⟨41426, by decide⟩]
def part3 : List (Fin 77381) := [⟨41427, by decide⟩,⟨41428, by decide⟩,⟨41429, by decide⟩,⟨41430, by decide⟩,⟨41431, by decide⟩,⟨41432, by decide⟩,⟨41433, by decide⟩,⟨41434, by decide⟩,⟨41435, by decide⟩,⟨41436, by decide⟩,⟨41437, by decide⟩,⟨41438, by decide⟩,⟨41439, by decide⟩,⟨41440, by decide⟩,⟨41441, by decide⟩,⟨41442, by decide⟩]
def part4 : List (Fin 77381) := [⟨41443, by decide⟩,⟨41444, by decide⟩,⟨41445, by decide⟩,⟨41446, by decide⟩,⟨41447, by decide⟩,⟨41448, by decide⟩,⟨41449, by decide⟩,⟨41450, by decide⟩,⟨41451, by decide⟩,⟨41452, by decide⟩,⟨41453, by decide⟩,⟨41454, by decide⟩,⟨41455, by decide⟩,⟨41456, by decide⟩,⟨41457, by decide⟩,⟨41458, by decide⟩]
def part5 : List (Fin 77381) := [⟨41459, by decide⟩,⟨41460, by decide⟩,⟨41461, by decide⟩,⟨41462, by decide⟩,⟨41463, by decide⟩,⟨41464, by decide⟩,⟨41465, by decide⟩,⟨41466, by decide⟩,⟨41467, by decide⟩,⟨41468, by decide⟩,⟨41469, by decide⟩,⟨41470, by decide⟩,⟨41471, by decide⟩,⟨41472, by decide⟩,⟨41473, by decide⟩,⟨41474, by decide⟩]
def part6 : List (Fin 77381) := [⟨41475, by decide⟩,⟨41476, by decide⟩,⟨41477, by decide⟩,⟨41478, by decide⟩,⟨41479, by decide⟩,⟨41480, by decide⟩,⟨41481, by decide⟩,⟨41482, by decide⟩,⟨41483, by decide⟩,⟨41484, by decide⟩,⟨41485, by decide⟩,⟨41486, by decide⟩,⟨41487, by decide⟩,⟨41488, by decide⟩,⟨41489, by decide⟩,⟨41490, by decide⟩]
def part7 : List (Fin 77381) := [⟨41491, by decide⟩,⟨41492, by decide⟩,⟨41493, by decide⟩,⟨41494, by decide⟩,⟨41495, by decide⟩,⟨41496, by decide⟩,⟨41497, by decide⟩,⟨41498, by decide⟩,⟨41499, by decide⟩,⟨41500, by decide⟩,⟨41501, by decide⟩,⟨41502, by decide⟩,⟨41503, by decide⟩,⟨41504, by decide⟩,⟨41505, by decide⟩,⟨41506, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41379 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41379 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41379
