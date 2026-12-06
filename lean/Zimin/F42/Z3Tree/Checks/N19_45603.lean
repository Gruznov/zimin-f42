import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45603`: IDs 45603 … 45730

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45603 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45603
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45603, by decide⟩,⟨45604, by decide⟩,⟨45605, by decide⟩,⟨45606, by decide⟩,⟨45607, by decide⟩,⟨45608, by decide⟩,⟨45609, by decide⟩,⟨45610, by decide⟩,⟨45611, by decide⟩,⟨45612, by decide⟩,⟨45613, by decide⟩,⟨45614, by decide⟩,⟨45615, by decide⟩,⟨45616, by decide⟩,⟨45617, by decide⟩,⟨45618, by decide⟩]
def part1 : List (Fin 77381) := [⟨45619, by decide⟩,⟨45620, by decide⟩,⟨45621, by decide⟩,⟨45622, by decide⟩,⟨45623, by decide⟩,⟨45624, by decide⟩,⟨45625, by decide⟩,⟨45626, by decide⟩,⟨45627, by decide⟩,⟨45628, by decide⟩,⟨45629, by decide⟩,⟨45630, by decide⟩,⟨45631, by decide⟩,⟨45632, by decide⟩,⟨45633, by decide⟩,⟨45634, by decide⟩]
def part2 : List (Fin 77381) := [⟨45635, by decide⟩,⟨45636, by decide⟩,⟨45637, by decide⟩,⟨45638, by decide⟩,⟨45639, by decide⟩,⟨45640, by decide⟩,⟨45641, by decide⟩,⟨45642, by decide⟩,⟨45643, by decide⟩,⟨45644, by decide⟩,⟨45645, by decide⟩,⟨45646, by decide⟩,⟨45647, by decide⟩,⟨45648, by decide⟩,⟨45649, by decide⟩,⟨45650, by decide⟩]
def part3 : List (Fin 77381) := [⟨45651, by decide⟩,⟨45652, by decide⟩,⟨45653, by decide⟩,⟨45654, by decide⟩,⟨45655, by decide⟩,⟨45656, by decide⟩,⟨45657, by decide⟩,⟨45658, by decide⟩,⟨45659, by decide⟩,⟨45660, by decide⟩,⟨45661, by decide⟩,⟨45662, by decide⟩,⟨45663, by decide⟩,⟨45664, by decide⟩,⟨45665, by decide⟩,⟨45666, by decide⟩]
def part4 : List (Fin 77381) := [⟨45667, by decide⟩,⟨45668, by decide⟩,⟨45669, by decide⟩,⟨45670, by decide⟩,⟨45671, by decide⟩,⟨45672, by decide⟩,⟨45673, by decide⟩,⟨45674, by decide⟩,⟨45675, by decide⟩,⟨45676, by decide⟩,⟨45677, by decide⟩,⟨45678, by decide⟩,⟨45679, by decide⟩,⟨45680, by decide⟩,⟨45681, by decide⟩,⟨45682, by decide⟩]
def part5 : List (Fin 77381) := [⟨45683, by decide⟩,⟨45684, by decide⟩,⟨45685, by decide⟩,⟨45686, by decide⟩,⟨45687, by decide⟩,⟨45688, by decide⟩,⟨45689, by decide⟩,⟨45690, by decide⟩,⟨45691, by decide⟩,⟨45692, by decide⟩,⟨45693, by decide⟩,⟨45694, by decide⟩,⟨45695, by decide⟩,⟨45696, by decide⟩,⟨45697, by decide⟩,⟨45698, by decide⟩]
def part6 : List (Fin 77381) := [⟨45699, by decide⟩,⟨45700, by decide⟩,⟨45701, by decide⟩,⟨45702, by decide⟩,⟨45703, by decide⟩,⟨45704, by decide⟩,⟨45705, by decide⟩,⟨45706, by decide⟩,⟨45707, by decide⟩,⟨45708, by decide⟩,⟨45709, by decide⟩,⟨45710, by decide⟩,⟨45711, by decide⟩,⟨45712, by decide⟩,⟨45713, by decide⟩,⟨45714, by decide⟩]
def part7 : List (Fin 77381) := [⟨45715, by decide⟩,⟨45716, by decide⟩,⟨45717, by decide⟩,⟨45718, by decide⟩,⟨45719, by decide⟩,⟨45720, by decide⟩,⟨45721, by decide⟩,⟨45722, by decide⟩,⟨45723, by decide⟩,⟨45724, by decide⟩,⟨45725, by decide⟩,⟨45726, by decide⟩,⟨45727, by decide⟩,⟨45728, by decide⟩,⟨45729, by decide⟩,⟨45730, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45603 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45603 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45603
