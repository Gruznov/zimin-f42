import Zimin.F42.Z3Full.Table303

/-!
# Z3Full — node checks `Node24`: IDs 72391 … 72518

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over
`blockIds 72391 128`, proved in 8 explicit parts of at most 16 IDs by plain `decide`
(checked by the kernel; no native evaluation) and composed with `nodeChecks_append`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Node24
open Words Z3Core Z3Table Z3Prefix

def part0 : List (Fin 77381) := [⟨72391, by decide⟩,⟨72392, by decide⟩,⟨72393, by decide⟩,⟨72394, by decide⟩,⟨72395, by decide⟩,⟨72396, by decide⟩,⟨72397, by decide⟩,⟨72398, by decide⟩,⟨72399, by decide⟩,⟨72400, by decide⟩,⟨72401, by decide⟩,⟨72402, by decide⟩,⟨72403, by decide⟩,⟨72404, by decide⟩,⟨72405, by decide⟩,⟨72406, by decide⟩]
def part1 : List (Fin 77381) := [⟨72407, by decide⟩,⟨72408, by decide⟩,⟨72409, by decide⟩,⟨72410, by decide⟩,⟨72411, by decide⟩,⟨72412, by decide⟩,⟨72413, by decide⟩,⟨72414, by decide⟩,⟨72415, by decide⟩,⟨72416, by decide⟩,⟨72417, by decide⟩,⟨72418, by decide⟩,⟨72419, by decide⟩,⟨72420, by decide⟩,⟨72421, by decide⟩,⟨72422, by decide⟩]
def part2 : List (Fin 77381) := [⟨72423, by decide⟩,⟨72424, by decide⟩,⟨72425, by decide⟩,⟨72426, by decide⟩,⟨72427, by decide⟩,⟨72428, by decide⟩,⟨72429, by decide⟩,⟨72430, by decide⟩,⟨72431, by decide⟩,⟨72432, by decide⟩,⟨72433, by decide⟩,⟨72434, by decide⟩,⟨72435, by decide⟩,⟨72436, by decide⟩,⟨72437, by decide⟩,⟨72438, by decide⟩]
def part3 : List (Fin 77381) := [⟨72439, by decide⟩,⟨72440, by decide⟩,⟨72441, by decide⟩,⟨72442, by decide⟩,⟨72443, by decide⟩,⟨72444, by decide⟩,⟨72445, by decide⟩,⟨72446, by decide⟩,⟨72447, by decide⟩,⟨72448, by decide⟩,⟨72449, by decide⟩,⟨72450, by decide⟩,⟨72451, by decide⟩,⟨72452, by decide⟩,⟨72453, by decide⟩,⟨72454, by decide⟩]
def part4 : List (Fin 77381) := [⟨72455, by decide⟩,⟨72456, by decide⟩,⟨72457, by decide⟩,⟨72458, by decide⟩,⟨72459, by decide⟩,⟨72460, by decide⟩,⟨72461, by decide⟩,⟨72462, by decide⟩,⟨72463, by decide⟩,⟨72464, by decide⟩,⟨72465, by decide⟩,⟨72466, by decide⟩,⟨72467, by decide⟩,⟨72468, by decide⟩,⟨72469, by decide⟩,⟨72470, by decide⟩]
def part5 : List (Fin 77381) := [⟨72471, by decide⟩,⟨72472, by decide⟩,⟨72473, by decide⟩,⟨72474, by decide⟩,⟨72475, by decide⟩,⟨72476, by decide⟩,⟨72477, by decide⟩,⟨72478, by decide⟩,⟨72479, by decide⟩,⟨72480, by decide⟩,⟨72481, by decide⟩,⟨72482, by decide⟩,⟨72483, by decide⟩,⟨72484, by decide⟩,⟨72485, by decide⟩,⟨72486, by decide⟩]
def part6 : List (Fin 77381) := [⟨72487, by decide⟩,⟨72488, by decide⟩,⟨72489, by decide⟩,⟨72490, by decide⟩,⟨72491, by decide⟩,⟨72492, by decide⟩,⟨72493, by decide⟩,⟨72494, by decide⟩,⟨72495, by decide⟩,⟨72496, by decide⟩,⟨72497, by decide⟩,⟨72498, by decide⟩,⟨72499, by decide⟩,⟨72500, by decide⟩,⟨72501, by decide⟩,⟨72502, by decide⟩]
def part7 : List (Fin 77381) := [⟨72503, by decide⟩,⟨72504, by decide⟩,⟨72505, by decide⟩,⟨72506, by decide⟩,⟨72507, by decide⟩,⟨72508, by decide⟩,⟨72509, by decide⟩,⟨72510, by decide⟩,⟨72511, by decide⟩,⟨72512, by decide⟩,⟨72513, by decide⟩,⟨72514, by decide⟩,⟨72515, by decide⟩,⟨72516, by decide⟩,⟨72517, by decide⟩,⟨72518, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72391 128 := by decide
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72391 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Full.Checks.Node24
