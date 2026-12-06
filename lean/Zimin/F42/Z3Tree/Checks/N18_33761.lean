import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33761`: IDs 33761 … 33888

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33761 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33761
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33761, by decide⟩,⟨33762, by decide⟩,⟨33763, by decide⟩,⟨33764, by decide⟩,⟨33765, by decide⟩,⟨33766, by decide⟩,⟨33767, by decide⟩,⟨33768, by decide⟩,⟨33769, by decide⟩,⟨33770, by decide⟩,⟨33771, by decide⟩,⟨33772, by decide⟩,⟨33773, by decide⟩,⟨33774, by decide⟩,⟨33775, by decide⟩,⟨33776, by decide⟩]
def part1 : List (Fin 77381) := [⟨33777, by decide⟩,⟨33778, by decide⟩,⟨33779, by decide⟩,⟨33780, by decide⟩,⟨33781, by decide⟩,⟨33782, by decide⟩,⟨33783, by decide⟩,⟨33784, by decide⟩,⟨33785, by decide⟩,⟨33786, by decide⟩,⟨33787, by decide⟩,⟨33788, by decide⟩,⟨33789, by decide⟩,⟨33790, by decide⟩,⟨33791, by decide⟩,⟨33792, by decide⟩]
def part2 : List (Fin 77381) := [⟨33793, by decide⟩,⟨33794, by decide⟩,⟨33795, by decide⟩,⟨33796, by decide⟩,⟨33797, by decide⟩,⟨33798, by decide⟩,⟨33799, by decide⟩,⟨33800, by decide⟩,⟨33801, by decide⟩,⟨33802, by decide⟩,⟨33803, by decide⟩,⟨33804, by decide⟩,⟨33805, by decide⟩,⟨33806, by decide⟩,⟨33807, by decide⟩,⟨33808, by decide⟩]
def part3 : List (Fin 77381) := [⟨33809, by decide⟩,⟨33810, by decide⟩,⟨33811, by decide⟩,⟨33812, by decide⟩,⟨33813, by decide⟩,⟨33814, by decide⟩,⟨33815, by decide⟩,⟨33816, by decide⟩,⟨33817, by decide⟩,⟨33818, by decide⟩,⟨33819, by decide⟩,⟨33820, by decide⟩,⟨33821, by decide⟩,⟨33822, by decide⟩,⟨33823, by decide⟩,⟨33824, by decide⟩]
def part4 : List (Fin 77381) := [⟨33825, by decide⟩,⟨33826, by decide⟩,⟨33827, by decide⟩,⟨33828, by decide⟩,⟨33829, by decide⟩,⟨33830, by decide⟩,⟨33831, by decide⟩,⟨33832, by decide⟩,⟨33833, by decide⟩,⟨33834, by decide⟩,⟨33835, by decide⟩,⟨33836, by decide⟩,⟨33837, by decide⟩,⟨33838, by decide⟩,⟨33839, by decide⟩,⟨33840, by decide⟩]
def part5 : List (Fin 77381) := [⟨33841, by decide⟩,⟨33842, by decide⟩,⟨33843, by decide⟩,⟨33844, by decide⟩,⟨33845, by decide⟩,⟨33846, by decide⟩,⟨33847, by decide⟩,⟨33848, by decide⟩,⟨33849, by decide⟩,⟨33850, by decide⟩,⟨33851, by decide⟩,⟨33852, by decide⟩,⟨33853, by decide⟩,⟨33854, by decide⟩,⟨33855, by decide⟩,⟨33856, by decide⟩]
def part6 : List (Fin 77381) := [⟨33857, by decide⟩,⟨33858, by decide⟩,⟨33859, by decide⟩,⟨33860, by decide⟩,⟨33861, by decide⟩,⟨33862, by decide⟩,⟨33863, by decide⟩,⟨33864, by decide⟩,⟨33865, by decide⟩,⟨33866, by decide⟩,⟨33867, by decide⟩,⟨33868, by decide⟩,⟨33869, by decide⟩,⟨33870, by decide⟩,⟨33871, by decide⟩,⟨33872, by decide⟩]
def part7 : List (Fin 77381) := [⟨33873, by decide⟩,⟨33874, by decide⟩,⟨33875, by decide⟩,⟨33876, by decide⟩,⟨33877, by decide⟩,⟨33878, by decide⟩,⟨33879, by decide⟩,⟨33880, by decide⟩,⟨33881, by decide⟩,⟨33882, by decide⟩,⟨33883, by decide⟩,⟨33884, by decide⟩,⟨33885, by decide⟩,⟨33886, by decide⟩,⟨33887, by decide⟩,⟨33888, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33761 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33761 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33761
