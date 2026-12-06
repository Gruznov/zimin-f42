import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73543`: IDs 73543 … 73670

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73543 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73543
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73543, by decide⟩,⟨73544, by decide⟩,⟨73545, by decide⟩,⟨73546, by decide⟩,⟨73547, by decide⟩,⟨73548, by decide⟩,⟨73549, by decide⟩,⟨73550, by decide⟩,⟨73551, by decide⟩,⟨73552, by decide⟩,⟨73553, by decide⟩,⟨73554, by decide⟩,⟨73555, by decide⟩,⟨73556, by decide⟩,⟨73557, by decide⟩,⟨73558, by decide⟩]
def part1 : List (Fin 77381) := [⟨73559, by decide⟩,⟨73560, by decide⟩,⟨73561, by decide⟩,⟨73562, by decide⟩,⟨73563, by decide⟩,⟨73564, by decide⟩,⟨73565, by decide⟩,⟨73566, by decide⟩,⟨73567, by decide⟩,⟨73568, by decide⟩,⟨73569, by decide⟩,⟨73570, by decide⟩,⟨73571, by decide⟩,⟨73572, by decide⟩,⟨73573, by decide⟩,⟨73574, by decide⟩]
def part2 : List (Fin 77381) := [⟨73575, by decide⟩,⟨73576, by decide⟩,⟨73577, by decide⟩,⟨73578, by decide⟩,⟨73579, by decide⟩,⟨73580, by decide⟩,⟨73581, by decide⟩,⟨73582, by decide⟩,⟨73583, by decide⟩,⟨73584, by decide⟩,⟨73585, by decide⟩,⟨73586, by decide⟩,⟨73587, by decide⟩,⟨73588, by decide⟩,⟨73589, by decide⟩,⟨73590, by decide⟩]
def part3 : List (Fin 77381) := [⟨73591, by decide⟩,⟨73592, by decide⟩,⟨73593, by decide⟩,⟨73594, by decide⟩,⟨73595, by decide⟩,⟨73596, by decide⟩,⟨73597, by decide⟩,⟨73598, by decide⟩,⟨73599, by decide⟩,⟨73600, by decide⟩,⟨73601, by decide⟩,⟨73602, by decide⟩,⟨73603, by decide⟩,⟨73604, by decide⟩,⟨73605, by decide⟩,⟨73606, by decide⟩]
def part4 : List (Fin 77381) := [⟨73607, by decide⟩,⟨73608, by decide⟩,⟨73609, by decide⟩,⟨73610, by decide⟩,⟨73611, by decide⟩,⟨73612, by decide⟩,⟨73613, by decide⟩,⟨73614, by decide⟩,⟨73615, by decide⟩,⟨73616, by decide⟩,⟨73617, by decide⟩,⟨73618, by decide⟩,⟨73619, by decide⟩,⟨73620, by decide⟩,⟨73621, by decide⟩,⟨73622, by decide⟩]
def part5 : List (Fin 77381) := [⟨73623, by decide⟩,⟨73624, by decide⟩,⟨73625, by decide⟩,⟨73626, by decide⟩,⟨73627, by decide⟩,⟨73628, by decide⟩,⟨73629, by decide⟩,⟨73630, by decide⟩,⟨73631, by decide⟩,⟨73632, by decide⟩,⟨73633, by decide⟩,⟨73634, by decide⟩,⟨73635, by decide⟩,⟨73636, by decide⟩,⟨73637, by decide⟩,⟨73638, by decide⟩]
def part6 : List (Fin 77381) := [⟨73639, by decide⟩,⟨73640, by decide⟩,⟨73641, by decide⟩,⟨73642, by decide⟩,⟨73643, by decide⟩,⟨73644, by decide⟩,⟨73645, by decide⟩,⟨73646, by decide⟩,⟨73647, by decide⟩,⟨73648, by decide⟩,⟨73649, by decide⟩,⟨73650, by decide⟩,⟨73651, by decide⟩,⟨73652, by decide⟩,⟨73653, by decide⟩,⟨73654, by decide⟩]
def part7 : List (Fin 77381) := [⟨73655, by decide⟩,⟨73656, by decide⟩,⟨73657, by decide⟩,⟨73658, by decide⟩,⟨73659, by decide⟩,⟨73660, by decide⟩,⟨73661, by decide⟩,⟨73662, by decide⟩,⟨73663, by decide⟩,⟨73664, by decide⟩,⟨73665, by decide⟩,⟨73666, by decide⟩,⟨73667, by decide⟩,⟨73668, by decide⟩,⟨73669, by decide⟩,⟨73670, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73543 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73543 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73543
