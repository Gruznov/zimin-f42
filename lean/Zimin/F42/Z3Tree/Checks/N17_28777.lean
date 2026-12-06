import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_28777`: IDs 28777 … 28896

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 28777 120`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_28777
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨28777, by decide⟩,⟨28778, by decide⟩,⟨28779, by decide⟩,⟨28780, by decide⟩,⟨28781, by decide⟩,⟨28782, by decide⟩,⟨28783, by decide⟩,⟨28784, by decide⟩,⟨28785, by decide⟩,⟨28786, by decide⟩,⟨28787, by decide⟩,⟨28788, by decide⟩,⟨28789, by decide⟩,⟨28790, by decide⟩,⟨28791, by decide⟩,⟨28792, by decide⟩]
def part1 : List (Fin 77381) := [⟨28793, by decide⟩,⟨28794, by decide⟩,⟨28795, by decide⟩,⟨28796, by decide⟩,⟨28797, by decide⟩,⟨28798, by decide⟩,⟨28799, by decide⟩,⟨28800, by decide⟩,⟨28801, by decide⟩,⟨28802, by decide⟩,⟨28803, by decide⟩,⟨28804, by decide⟩,⟨28805, by decide⟩,⟨28806, by decide⟩,⟨28807, by decide⟩,⟨28808, by decide⟩]
def part2 : List (Fin 77381) := [⟨28809, by decide⟩,⟨28810, by decide⟩,⟨28811, by decide⟩,⟨28812, by decide⟩,⟨28813, by decide⟩,⟨28814, by decide⟩,⟨28815, by decide⟩,⟨28816, by decide⟩,⟨28817, by decide⟩,⟨28818, by decide⟩,⟨28819, by decide⟩,⟨28820, by decide⟩,⟨28821, by decide⟩,⟨28822, by decide⟩,⟨28823, by decide⟩,⟨28824, by decide⟩]
def part3 : List (Fin 77381) := [⟨28825, by decide⟩,⟨28826, by decide⟩,⟨28827, by decide⟩,⟨28828, by decide⟩,⟨28829, by decide⟩,⟨28830, by decide⟩,⟨28831, by decide⟩,⟨28832, by decide⟩,⟨28833, by decide⟩,⟨28834, by decide⟩,⟨28835, by decide⟩,⟨28836, by decide⟩,⟨28837, by decide⟩,⟨28838, by decide⟩,⟨28839, by decide⟩,⟨28840, by decide⟩]
def part4 : List (Fin 77381) := [⟨28841, by decide⟩,⟨28842, by decide⟩,⟨28843, by decide⟩,⟨28844, by decide⟩,⟨28845, by decide⟩,⟨28846, by decide⟩,⟨28847, by decide⟩,⟨28848, by decide⟩,⟨28849, by decide⟩,⟨28850, by decide⟩,⟨28851, by decide⟩,⟨28852, by decide⟩,⟨28853, by decide⟩,⟨28854, by decide⟩,⟨28855, by decide⟩,⟨28856, by decide⟩]
def part5 : List (Fin 77381) := [⟨28857, by decide⟩,⟨28858, by decide⟩,⟨28859, by decide⟩,⟨28860, by decide⟩,⟨28861, by decide⟩,⟨28862, by decide⟩,⟨28863, by decide⟩,⟨28864, by decide⟩,⟨28865, by decide⟩,⟨28866, by decide⟩,⟨28867, by decide⟩,⟨28868, by decide⟩,⟨28869, by decide⟩,⟨28870, by decide⟩,⟨28871, by decide⟩,⟨28872, by decide⟩]
def part6 : List (Fin 77381) := [⟨28873, by decide⟩,⟨28874, by decide⟩,⟨28875, by decide⟩,⟨28876, by decide⟩,⟨28877, by decide⟩,⟨28878, by decide⟩,⟨28879, by decide⟩,⟨28880, by decide⟩,⟨28881, by decide⟩,⟨28882, by decide⟩,⟨28883, by decide⟩,⟨28884, by decide⟩,⟨28885, by decide⟩,⟨28886, by decide⟩,⟨28887, by decide⟩,⟨28888, by decide⟩]
def part7 : List (Fin 77381) := [⟨28889, by decide⟩,⟨28890, by decide⟩,⟨28891, by decide⟩,⟨28892, by decide⟩,⟨28893, by decide⟩,⟨28894, by decide⟩,⟨28895, by decide⟩,⟨28896, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 28777 120 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 28777 120) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_28777
