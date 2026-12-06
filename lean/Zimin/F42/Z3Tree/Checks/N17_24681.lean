import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24681`: IDs 24681 … 24808

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24681 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24681
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24681, by decide⟩,⟨24682, by decide⟩,⟨24683, by decide⟩,⟨24684, by decide⟩,⟨24685, by decide⟩,⟨24686, by decide⟩,⟨24687, by decide⟩,⟨24688, by decide⟩,⟨24689, by decide⟩,⟨24690, by decide⟩,⟨24691, by decide⟩,⟨24692, by decide⟩,⟨24693, by decide⟩,⟨24694, by decide⟩,⟨24695, by decide⟩,⟨24696, by decide⟩]
def part1 : List (Fin 77381) := [⟨24697, by decide⟩,⟨24698, by decide⟩,⟨24699, by decide⟩,⟨24700, by decide⟩,⟨24701, by decide⟩,⟨24702, by decide⟩,⟨24703, by decide⟩,⟨24704, by decide⟩,⟨24705, by decide⟩,⟨24706, by decide⟩,⟨24707, by decide⟩,⟨24708, by decide⟩,⟨24709, by decide⟩,⟨24710, by decide⟩,⟨24711, by decide⟩,⟨24712, by decide⟩]
def part2 : List (Fin 77381) := [⟨24713, by decide⟩,⟨24714, by decide⟩,⟨24715, by decide⟩,⟨24716, by decide⟩,⟨24717, by decide⟩,⟨24718, by decide⟩,⟨24719, by decide⟩,⟨24720, by decide⟩,⟨24721, by decide⟩,⟨24722, by decide⟩,⟨24723, by decide⟩,⟨24724, by decide⟩,⟨24725, by decide⟩,⟨24726, by decide⟩,⟨24727, by decide⟩,⟨24728, by decide⟩]
def part3 : List (Fin 77381) := [⟨24729, by decide⟩,⟨24730, by decide⟩,⟨24731, by decide⟩,⟨24732, by decide⟩,⟨24733, by decide⟩,⟨24734, by decide⟩,⟨24735, by decide⟩,⟨24736, by decide⟩,⟨24737, by decide⟩,⟨24738, by decide⟩,⟨24739, by decide⟩,⟨24740, by decide⟩,⟨24741, by decide⟩,⟨24742, by decide⟩,⟨24743, by decide⟩,⟨24744, by decide⟩]
def part4 : List (Fin 77381) := [⟨24745, by decide⟩,⟨24746, by decide⟩,⟨24747, by decide⟩,⟨24748, by decide⟩,⟨24749, by decide⟩,⟨24750, by decide⟩,⟨24751, by decide⟩,⟨24752, by decide⟩,⟨24753, by decide⟩,⟨24754, by decide⟩,⟨24755, by decide⟩,⟨24756, by decide⟩,⟨24757, by decide⟩,⟨24758, by decide⟩,⟨24759, by decide⟩,⟨24760, by decide⟩]
def part5 : List (Fin 77381) := [⟨24761, by decide⟩,⟨24762, by decide⟩,⟨24763, by decide⟩,⟨24764, by decide⟩,⟨24765, by decide⟩,⟨24766, by decide⟩,⟨24767, by decide⟩,⟨24768, by decide⟩,⟨24769, by decide⟩,⟨24770, by decide⟩,⟨24771, by decide⟩,⟨24772, by decide⟩,⟨24773, by decide⟩,⟨24774, by decide⟩,⟨24775, by decide⟩,⟨24776, by decide⟩]
def part6 : List (Fin 77381) := [⟨24777, by decide⟩,⟨24778, by decide⟩,⟨24779, by decide⟩,⟨24780, by decide⟩,⟨24781, by decide⟩,⟨24782, by decide⟩,⟨24783, by decide⟩,⟨24784, by decide⟩,⟨24785, by decide⟩,⟨24786, by decide⟩,⟨24787, by decide⟩,⟨24788, by decide⟩,⟨24789, by decide⟩,⟨24790, by decide⟩,⟨24791, by decide⟩,⟨24792, by decide⟩]
def part7 : List (Fin 77381) := [⟨24793, by decide⟩,⟨24794, by decide⟩,⟨24795, by decide⟩,⟨24796, by decide⟩,⟨24797, by decide⟩,⟨24798, by decide⟩,⟨24799, by decide⟩,⟨24800, by decide⟩,⟨24801, by decide⟩,⟨24802, by decide⟩,⟨24803, by decide⟩,⟨24804, by decide⟩,⟨24805, by decide⟩,⟨24806, by decide⟩,⟨24807, by decide⟩,⟨24808, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24681 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24681 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24681
