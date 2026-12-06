import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61723`: IDs 61723 … 61850

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61723 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61723
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61723, by decide⟩,⟨61724, by decide⟩,⟨61725, by decide⟩,⟨61726, by decide⟩,⟨61727, by decide⟩,⟨61728, by decide⟩,⟨61729, by decide⟩,⟨61730, by decide⟩,⟨61731, by decide⟩,⟨61732, by decide⟩,⟨61733, by decide⟩,⟨61734, by decide⟩,⟨61735, by decide⟩,⟨61736, by decide⟩,⟨61737, by decide⟩,⟨61738, by decide⟩]
def part1 : List (Fin 77381) := [⟨61739, by decide⟩,⟨61740, by decide⟩,⟨61741, by decide⟩,⟨61742, by decide⟩,⟨61743, by decide⟩,⟨61744, by decide⟩,⟨61745, by decide⟩,⟨61746, by decide⟩,⟨61747, by decide⟩,⟨61748, by decide⟩,⟨61749, by decide⟩,⟨61750, by decide⟩,⟨61751, by decide⟩,⟨61752, by decide⟩,⟨61753, by decide⟩,⟨61754, by decide⟩]
def part2 : List (Fin 77381) := [⟨61755, by decide⟩,⟨61756, by decide⟩,⟨61757, by decide⟩,⟨61758, by decide⟩,⟨61759, by decide⟩,⟨61760, by decide⟩,⟨61761, by decide⟩,⟨61762, by decide⟩,⟨61763, by decide⟩,⟨61764, by decide⟩,⟨61765, by decide⟩,⟨61766, by decide⟩,⟨61767, by decide⟩,⟨61768, by decide⟩,⟨61769, by decide⟩,⟨61770, by decide⟩]
def part3 : List (Fin 77381) := [⟨61771, by decide⟩,⟨61772, by decide⟩,⟨61773, by decide⟩,⟨61774, by decide⟩,⟨61775, by decide⟩,⟨61776, by decide⟩,⟨61777, by decide⟩,⟨61778, by decide⟩,⟨61779, by decide⟩,⟨61780, by decide⟩,⟨61781, by decide⟩,⟨61782, by decide⟩,⟨61783, by decide⟩,⟨61784, by decide⟩,⟨61785, by decide⟩,⟨61786, by decide⟩]
def part4 : List (Fin 77381) := [⟨61787, by decide⟩,⟨61788, by decide⟩,⟨61789, by decide⟩,⟨61790, by decide⟩,⟨61791, by decide⟩,⟨61792, by decide⟩,⟨61793, by decide⟩,⟨61794, by decide⟩,⟨61795, by decide⟩,⟨61796, by decide⟩,⟨61797, by decide⟩,⟨61798, by decide⟩,⟨61799, by decide⟩,⟨61800, by decide⟩,⟨61801, by decide⟩,⟨61802, by decide⟩]
def part5 : List (Fin 77381) := [⟨61803, by decide⟩,⟨61804, by decide⟩,⟨61805, by decide⟩,⟨61806, by decide⟩,⟨61807, by decide⟩,⟨61808, by decide⟩,⟨61809, by decide⟩,⟨61810, by decide⟩,⟨61811, by decide⟩,⟨61812, by decide⟩,⟨61813, by decide⟩,⟨61814, by decide⟩,⟨61815, by decide⟩,⟨61816, by decide⟩,⟨61817, by decide⟩,⟨61818, by decide⟩]
def part6 : List (Fin 77381) := [⟨61819, by decide⟩,⟨61820, by decide⟩,⟨61821, by decide⟩,⟨61822, by decide⟩,⟨61823, by decide⟩,⟨61824, by decide⟩,⟨61825, by decide⟩,⟨61826, by decide⟩,⟨61827, by decide⟩,⟨61828, by decide⟩,⟨61829, by decide⟩,⟨61830, by decide⟩,⟨61831, by decide⟩,⟨61832, by decide⟩,⟨61833, by decide⟩,⟨61834, by decide⟩]
def part7 : List (Fin 77381) := [⟨61835, by decide⟩,⟨61836, by decide⟩,⟨61837, by decide⟩,⟨61838, by decide⟩,⟨61839, by decide⟩,⟨61840, by decide⟩,⟨61841, by decide⟩,⟨61842, by decide⟩,⟨61843, by decide⟩,⟨61844, by decide⟩,⟨61845, by decide⟩,⟨61846, by decide⟩,⟨61847, by decide⟩,⟨61848, by decide⟩,⟨61849, by decide⟩,⟨61850, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61723 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61723 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61723
