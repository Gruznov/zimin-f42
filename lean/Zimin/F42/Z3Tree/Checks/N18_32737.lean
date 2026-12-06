import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32737`: IDs 32737 … 32864

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32737 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32737
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32737, by decide⟩,⟨32738, by decide⟩,⟨32739, by decide⟩,⟨32740, by decide⟩,⟨32741, by decide⟩,⟨32742, by decide⟩,⟨32743, by decide⟩,⟨32744, by decide⟩,⟨32745, by decide⟩,⟨32746, by decide⟩,⟨32747, by decide⟩,⟨32748, by decide⟩,⟨32749, by decide⟩,⟨32750, by decide⟩,⟨32751, by decide⟩,⟨32752, by decide⟩]
def part1 : List (Fin 77381) := [⟨32753, by decide⟩,⟨32754, by decide⟩,⟨32755, by decide⟩,⟨32756, by decide⟩,⟨32757, by decide⟩,⟨32758, by decide⟩,⟨32759, by decide⟩,⟨32760, by decide⟩,⟨32761, by decide⟩,⟨32762, by decide⟩,⟨32763, by decide⟩,⟨32764, by decide⟩,⟨32765, by decide⟩,⟨32766, by decide⟩,⟨32767, by decide⟩,⟨32768, by decide⟩]
def part2 : List (Fin 77381) := [⟨32769, by decide⟩,⟨32770, by decide⟩,⟨32771, by decide⟩,⟨32772, by decide⟩,⟨32773, by decide⟩,⟨32774, by decide⟩,⟨32775, by decide⟩,⟨32776, by decide⟩,⟨32777, by decide⟩,⟨32778, by decide⟩,⟨32779, by decide⟩,⟨32780, by decide⟩,⟨32781, by decide⟩,⟨32782, by decide⟩,⟨32783, by decide⟩,⟨32784, by decide⟩]
def part3 : List (Fin 77381) := [⟨32785, by decide⟩,⟨32786, by decide⟩,⟨32787, by decide⟩,⟨32788, by decide⟩,⟨32789, by decide⟩,⟨32790, by decide⟩,⟨32791, by decide⟩,⟨32792, by decide⟩,⟨32793, by decide⟩,⟨32794, by decide⟩,⟨32795, by decide⟩,⟨32796, by decide⟩,⟨32797, by decide⟩,⟨32798, by decide⟩,⟨32799, by decide⟩,⟨32800, by decide⟩]
def part4 : List (Fin 77381) := [⟨32801, by decide⟩,⟨32802, by decide⟩,⟨32803, by decide⟩,⟨32804, by decide⟩,⟨32805, by decide⟩,⟨32806, by decide⟩,⟨32807, by decide⟩,⟨32808, by decide⟩,⟨32809, by decide⟩,⟨32810, by decide⟩,⟨32811, by decide⟩,⟨32812, by decide⟩,⟨32813, by decide⟩,⟨32814, by decide⟩,⟨32815, by decide⟩,⟨32816, by decide⟩]
def part5 : List (Fin 77381) := [⟨32817, by decide⟩,⟨32818, by decide⟩,⟨32819, by decide⟩,⟨32820, by decide⟩,⟨32821, by decide⟩,⟨32822, by decide⟩,⟨32823, by decide⟩,⟨32824, by decide⟩,⟨32825, by decide⟩,⟨32826, by decide⟩,⟨32827, by decide⟩,⟨32828, by decide⟩,⟨32829, by decide⟩,⟨32830, by decide⟩,⟨32831, by decide⟩,⟨32832, by decide⟩]
def part6 : List (Fin 77381) := [⟨32833, by decide⟩,⟨32834, by decide⟩,⟨32835, by decide⟩,⟨32836, by decide⟩,⟨32837, by decide⟩,⟨32838, by decide⟩,⟨32839, by decide⟩,⟨32840, by decide⟩,⟨32841, by decide⟩,⟨32842, by decide⟩,⟨32843, by decide⟩,⟨32844, by decide⟩,⟨32845, by decide⟩,⟨32846, by decide⟩,⟨32847, by decide⟩,⟨32848, by decide⟩]
def part7 : List (Fin 77381) := [⟨32849, by decide⟩,⟨32850, by decide⟩,⟨32851, by decide⟩,⟨32852, by decide⟩,⟨32853, by decide⟩,⟨32854, by decide⟩,⟨32855, by decide⟩,⟨32856, by decide⟩,⟨32857, by decide⟩,⟨32858, by decide⟩,⟨32859, by decide⟩,⟨32860, by decide⟩,⟨32861, by decide⟩,⟨32862, by decide⟩,⟨32863, by decide⟩,⟨32864, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32737 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32737 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32737
