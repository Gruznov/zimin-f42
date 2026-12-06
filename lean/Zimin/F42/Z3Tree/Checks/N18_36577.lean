import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_36577`: IDs 36577 … 36704

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 36577 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_36577
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨36577, by decide⟩,⟨36578, by decide⟩,⟨36579, by decide⟩,⟨36580, by decide⟩,⟨36581, by decide⟩,⟨36582, by decide⟩,⟨36583, by decide⟩,⟨36584, by decide⟩,⟨36585, by decide⟩,⟨36586, by decide⟩,⟨36587, by decide⟩,⟨36588, by decide⟩,⟨36589, by decide⟩,⟨36590, by decide⟩,⟨36591, by decide⟩,⟨36592, by decide⟩]
def part1 : List (Fin 77381) := [⟨36593, by decide⟩,⟨36594, by decide⟩,⟨36595, by decide⟩,⟨36596, by decide⟩,⟨36597, by decide⟩,⟨36598, by decide⟩,⟨36599, by decide⟩,⟨36600, by decide⟩,⟨36601, by decide⟩,⟨36602, by decide⟩,⟨36603, by decide⟩,⟨36604, by decide⟩,⟨36605, by decide⟩,⟨36606, by decide⟩,⟨36607, by decide⟩,⟨36608, by decide⟩]
def part2 : List (Fin 77381) := [⟨36609, by decide⟩,⟨36610, by decide⟩,⟨36611, by decide⟩,⟨36612, by decide⟩,⟨36613, by decide⟩,⟨36614, by decide⟩,⟨36615, by decide⟩,⟨36616, by decide⟩,⟨36617, by decide⟩,⟨36618, by decide⟩,⟨36619, by decide⟩,⟨36620, by decide⟩,⟨36621, by decide⟩,⟨36622, by decide⟩,⟨36623, by decide⟩,⟨36624, by decide⟩]
def part3 : List (Fin 77381) := [⟨36625, by decide⟩,⟨36626, by decide⟩,⟨36627, by decide⟩,⟨36628, by decide⟩,⟨36629, by decide⟩,⟨36630, by decide⟩,⟨36631, by decide⟩,⟨36632, by decide⟩,⟨36633, by decide⟩,⟨36634, by decide⟩,⟨36635, by decide⟩,⟨36636, by decide⟩,⟨36637, by decide⟩,⟨36638, by decide⟩,⟨36639, by decide⟩,⟨36640, by decide⟩]
def part4 : List (Fin 77381) := [⟨36641, by decide⟩,⟨36642, by decide⟩,⟨36643, by decide⟩,⟨36644, by decide⟩,⟨36645, by decide⟩,⟨36646, by decide⟩,⟨36647, by decide⟩,⟨36648, by decide⟩,⟨36649, by decide⟩,⟨36650, by decide⟩,⟨36651, by decide⟩,⟨36652, by decide⟩,⟨36653, by decide⟩,⟨36654, by decide⟩,⟨36655, by decide⟩,⟨36656, by decide⟩]
def part5 : List (Fin 77381) := [⟨36657, by decide⟩,⟨36658, by decide⟩,⟨36659, by decide⟩,⟨36660, by decide⟩,⟨36661, by decide⟩,⟨36662, by decide⟩,⟨36663, by decide⟩,⟨36664, by decide⟩,⟨36665, by decide⟩,⟨36666, by decide⟩,⟨36667, by decide⟩,⟨36668, by decide⟩,⟨36669, by decide⟩,⟨36670, by decide⟩,⟨36671, by decide⟩,⟨36672, by decide⟩]
def part6 : List (Fin 77381) := [⟨36673, by decide⟩,⟨36674, by decide⟩,⟨36675, by decide⟩,⟨36676, by decide⟩,⟨36677, by decide⟩,⟨36678, by decide⟩,⟨36679, by decide⟩,⟨36680, by decide⟩,⟨36681, by decide⟩,⟨36682, by decide⟩,⟨36683, by decide⟩,⟨36684, by decide⟩,⟨36685, by decide⟩,⟨36686, by decide⟩,⟨36687, by decide⟩,⟨36688, by decide⟩]
def part7 : List (Fin 77381) := [⟨36689, by decide⟩,⟨36690, by decide⟩,⟨36691, by decide⟩,⟨36692, by decide⟩,⟨36693, by decide⟩,⟨36694, by decide⟩,⟨36695, by decide⟩,⟨36696, by decide⟩,⟨36697, by decide⟩,⟨36698, by decide⟩,⟨36699, by decide⟩,⟨36700, by decide⟩,⟨36701, by decide⟩,⟨36702, by decide⟩,⟨36703, by decide⟩,⟨36704, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 36577 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 36577 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_36577
