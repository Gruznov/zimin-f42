import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50771`: IDs 50771 … 50898

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50771 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50771
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50771, by decide⟩,⟨50772, by decide⟩,⟨50773, by decide⟩,⟨50774, by decide⟩,⟨50775, by decide⟩,⟨50776, by decide⟩,⟨50777, by decide⟩,⟨50778, by decide⟩,⟨50779, by decide⟩,⟨50780, by decide⟩,⟨50781, by decide⟩,⟨50782, by decide⟩,⟨50783, by decide⟩,⟨50784, by decide⟩,⟨50785, by decide⟩,⟨50786, by decide⟩]
def part1 : List (Fin 77381) := [⟨50787, by decide⟩,⟨50788, by decide⟩,⟨50789, by decide⟩,⟨50790, by decide⟩,⟨50791, by decide⟩,⟨50792, by decide⟩,⟨50793, by decide⟩,⟨50794, by decide⟩,⟨50795, by decide⟩,⟨50796, by decide⟩,⟨50797, by decide⟩,⟨50798, by decide⟩,⟨50799, by decide⟩,⟨50800, by decide⟩,⟨50801, by decide⟩,⟨50802, by decide⟩]
def part2 : List (Fin 77381) := [⟨50803, by decide⟩,⟨50804, by decide⟩,⟨50805, by decide⟩,⟨50806, by decide⟩,⟨50807, by decide⟩,⟨50808, by decide⟩,⟨50809, by decide⟩,⟨50810, by decide⟩,⟨50811, by decide⟩,⟨50812, by decide⟩,⟨50813, by decide⟩,⟨50814, by decide⟩,⟨50815, by decide⟩,⟨50816, by decide⟩,⟨50817, by decide⟩,⟨50818, by decide⟩]
def part3 : List (Fin 77381) := [⟨50819, by decide⟩,⟨50820, by decide⟩,⟨50821, by decide⟩,⟨50822, by decide⟩,⟨50823, by decide⟩,⟨50824, by decide⟩,⟨50825, by decide⟩,⟨50826, by decide⟩,⟨50827, by decide⟩,⟨50828, by decide⟩,⟨50829, by decide⟩,⟨50830, by decide⟩,⟨50831, by decide⟩,⟨50832, by decide⟩,⟨50833, by decide⟩,⟨50834, by decide⟩]
def part4 : List (Fin 77381) := [⟨50835, by decide⟩,⟨50836, by decide⟩,⟨50837, by decide⟩,⟨50838, by decide⟩,⟨50839, by decide⟩,⟨50840, by decide⟩,⟨50841, by decide⟩,⟨50842, by decide⟩,⟨50843, by decide⟩,⟨50844, by decide⟩,⟨50845, by decide⟩,⟨50846, by decide⟩,⟨50847, by decide⟩,⟨50848, by decide⟩,⟨50849, by decide⟩,⟨50850, by decide⟩]
def part5 : List (Fin 77381) := [⟨50851, by decide⟩,⟨50852, by decide⟩,⟨50853, by decide⟩,⟨50854, by decide⟩,⟨50855, by decide⟩,⟨50856, by decide⟩,⟨50857, by decide⟩,⟨50858, by decide⟩,⟨50859, by decide⟩,⟨50860, by decide⟩,⟨50861, by decide⟩,⟨50862, by decide⟩,⟨50863, by decide⟩,⟨50864, by decide⟩,⟨50865, by decide⟩,⟨50866, by decide⟩]
def part6 : List (Fin 77381) := [⟨50867, by decide⟩,⟨50868, by decide⟩,⟨50869, by decide⟩,⟨50870, by decide⟩,⟨50871, by decide⟩,⟨50872, by decide⟩,⟨50873, by decide⟩,⟨50874, by decide⟩,⟨50875, by decide⟩,⟨50876, by decide⟩,⟨50877, by decide⟩,⟨50878, by decide⟩,⟨50879, by decide⟩,⟨50880, by decide⟩,⟨50881, by decide⟩,⟨50882, by decide⟩]
def part7 : List (Fin 77381) := [⟨50883, by decide⟩,⟨50884, by decide⟩,⟨50885, by decide⟩,⟨50886, by decide⟩,⟨50887, by decide⟩,⟨50888, by decide⟩,⟨50889, by decide⟩,⟨50890, by decide⟩,⟨50891, by decide⟩,⟨50892, by decide⟩,⟨50893, by decide⟩,⟨50894, by decide⟩,⟨50895, by decide⟩,⟨50896, by decide⟩,⟨50897, by decide⟩,⟨50898, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50771 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50771 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50771
