import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65731`: IDs 65731 … 65858

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65731 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65731
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65731, by decide⟩,⟨65732, by decide⟩,⟨65733, by decide⟩,⟨65734, by decide⟩,⟨65735, by decide⟩,⟨65736, by decide⟩,⟨65737, by decide⟩,⟨65738, by decide⟩,⟨65739, by decide⟩,⟨65740, by decide⟩,⟨65741, by decide⟩,⟨65742, by decide⟩,⟨65743, by decide⟩,⟨65744, by decide⟩,⟨65745, by decide⟩,⟨65746, by decide⟩]
def part1 : List (Fin 77381) := [⟨65747, by decide⟩,⟨65748, by decide⟩,⟨65749, by decide⟩,⟨65750, by decide⟩,⟨65751, by decide⟩,⟨65752, by decide⟩,⟨65753, by decide⟩,⟨65754, by decide⟩,⟨65755, by decide⟩,⟨65756, by decide⟩,⟨65757, by decide⟩,⟨65758, by decide⟩,⟨65759, by decide⟩,⟨65760, by decide⟩,⟨65761, by decide⟩,⟨65762, by decide⟩]
def part2 : List (Fin 77381) := [⟨65763, by decide⟩,⟨65764, by decide⟩,⟨65765, by decide⟩,⟨65766, by decide⟩,⟨65767, by decide⟩,⟨65768, by decide⟩,⟨65769, by decide⟩,⟨65770, by decide⟩,⟨65771, by decide⟩,⟨65772, by decide⟩,⟨65773, by decide⟩,⟨65774, by decide⟩,⟨65775, by decide⟩,⟨65776, by decide⟩,⟨65777, by decide⟩,⟨65778, by decide⟩]
def part3 : List (Fin 77381) := [⟨65779, by decide⟩,⟨65780, by decide⟩,⟨65781, by decide⟩,⟨65782, by decide⟩,⟨65783, by decide⟩,⟨65784, by decide⟩,⟨65785, by decide⟩,⟨65786, by decide⟩,⟨65787, by decide⟩,⟨65788, by decide⟩,⟨65789, by decide⟩,⟨65790, by decide⟩,⟨65791, by decide⟩,⟨65792, by decide⟩,⟨65793, by decide⟩,⟨65794, by decide⟩]
def part4 : List (Fin 77381) := [⟨65795, by decide⟩,⟨65796, by decide⟩,⟨65797, by decide⟩,⟨65798, by decide⟩,⟨65799, by decide⟩,⟨65800, by decide⟩,⟨65801, by decide⟩,⟨65802, by decide⟩,⟨65803, by decide⟩,⟨65804, by decide⟩,⟨65805, by decide⟩,⟨65806, by decide⟩,⟨65807, by decide⟩,⟨65808, by decide⟩,⟨65809, by decide⟩,⟨65810, by decide⟩]
def part5 : List (Fin 77381) := [⟨65811, by decide⟩,⟨65812, by decide⟩,⟨65813, by decide⟩,⟨65814, by decide⟩,⟨65815, by decide⟩,⟨65816, by decide⟩,⟨65817, by decide⟩,⟨65818, by decide⟩,⟨65819, by decide⟩,⟨65820, by decide⟩,⟨65821, by decide⟩,⟨65822, by decide⟩,⟨65823, by decide⟩,⟨65824, by decide⟩,⟨65825, by decide⟩,⟨65826, by decide⟩]
def part6 : List (Fin 77381) := [⟨65827, by decide⟩,⟨65828, by decide⟩,⟨65829, by decide⟩,⟨65830, by decide⟩,⟨65831, by decide⟩,⟨65832, by decide⟩,⟨65833, by decide⟩,⟨65834, by decide⟩,⟨65835, by decide⟩,⟨65836, by decide⟩,⟨65837, by decide⟩,⟨65838, by decide⟩,⟨65839, by decide⟩,⟨65840, by decide⟩,⟨65841, by decide⟩,⟨65842, by decide⟩]
def part7 : List (Fin 77381) := [⟨65843, by decide⟩,⟨65844, by decide⟩,⟨65845, by decide⟩,⟨65846, by decide⟩,⟨65847, by decide⟩,⟨65848, by decide⟩,⟨65849, by decide⟩,⟨65850, by decide⟩,⟨65851, by decide⟩,⟨65852, by decide⟩,⟨65853, by decide⟩,⟨65854, by decide⟩,⟨65855, by decide⟩,⟨65856, by decide⟩,⟨65857, by decide⟩,⟨65858, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65731 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65731 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65731
