import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23785`: IDs 23785 … 23912

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23785 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23785
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23785, by decide⟩,⟨23786, by decide⟩,⟨23787, by decide⟩,⟨23788, by decide⟩,⟨23789, by decide⟩,⟨23790, by decide⟩,⟨23791, by decide⟩,⟨23792, by decide⟩,⟨23793, by decide⟩,⟨23794, by decide⟩,⟨23795, by decide⟩,⟨23796, by decide⟩,⟨23797, by decide⟩,⟨23798, by decide⟩,⟨23799, by decide⟩,⟨23800, by decide⟩]
def part1 : List (Fin 77381) := [⟨23801, by decide⟩,⟨23802, by decide⟩,⟨23803, by decide⟩,⟨23804, by decide⟩,⟨23805, by decide⟩,⟨23806, by decide⟩,⟨23807, by decide⟩,⟨23808, by decide⟩,⟨23809, by decide⟩,⟨23810, by decide⟩,⟨23811, by decide⟩,⟨23812, by decide⟩,⟨23813, by decide⟩,⟨23814, by decide⟩,⟨23815, by decide⟩,⟨23816, by decide⟩]
def part2 : List (Fin 77381) := [⟨23817, by decide⟩,⟨23818, by decide⟩,⟨23819, by decide⟩,⟨23820, by decide⟩,⟨23821, by decide⟩,⟨23822, by decide⟩,⟨23823, by decide⟩,⟨23824, by decide⟩,⟨23825, by decide⟩,⟨23826, by decide⟩,⟨23827, by decide⟩,⟨23828, by decide⟩,⟨23829, by decide⟩,⟨23830, by decide⟩,⟨23831, by decide⟩,⟨23832, by decide⟩]
def part3 : List (Fin 77381) := [⟨23833, by decide⟩,⟨23834, by decide⟩,⟨23835, by decide⟩,⟨23836, by decide⟩,⟨23837, by decide⟩,⟨23838, by decide⟩,⟨23839, by decide⟩,⟨23840, by decide⟩,⟨23841, by decide⟩,⟨23842, by decide⟩,⟨23843, by decide⟩,⟨23844, by decide⟩,⟨23845, by decide⟩,⟨23846, by decide⟩,⟨23847, by decide⟩,⟨23848, by decide⟩]
def part4 : List (Fin 77381) := [⟨23849, by decide⟩,⟨23850, by decide⟩,⟨23851, by decide⟩,⟨23852, by decide⟩,⟨23853, by decide⟩,⟨23854, by decide⟩,⟨23855, by decide⟩,⟨23856, by decide⟩,⟨23857, by decide⟩,⟨23858, by decide⟩,⟨23859, by decide⟩,⟨23860, by decide⟩,⟨23861, by decide⟩,⟨23862, by decide⟩,⟨23863, by decide⟩,⟨23864, by decide⟩]
def part5 : List (Fin 77381) := [⟨23865, by decide⟩,⟨23866, by decide⟩,⟨23867, by decide⟩,⟨23868, by decide⟩,⟨23869, by decide⟩,⟨23870, by decide⟩,⟨23871, by decide⟩,⟨23872, by decide⟩,⟨23873, by decide⟩,⟨23874, by decide⟩,⟨23875, by decide⟩,⟨23876, by decide⟩,⟨23877, by decide⟩,⟨23878, by decide⟩,⟨23879, by decide⟩,⟨23880, by decide⟩]
def part6 : List (Fin 77381) := [⟨23881, by decide⟩,⟨23882, by decide⟩,⟨23883, by decide⟩,⟨23884, by decide⟩,⟨23885, by decide⟩,⟨23886, by decide⟩,⟨23887, by decide⟩,⟨23888, by decide⟩,⟨23889, by decide⟩,⟨23890, by decide⟩,⟨23891, by decide⟩,⟨23892, by decide⟩,⟨23893, by decide⟩,⟨23894, by decide⟩,⟨23895, by decide⟩,⟨23896, by decide⟩]
def part7 : List (Fin 77381) := [⟨23897, by decide⟩,⟨23898, by decide⟩,⟨23899, by decide⟩,⟨23900, by decide⟩,⟨23901, by decide⟩,⟨23902, by decide⟩,⟨23903, by decide⟩,⟨23904, by decide⟩,⟨23905, by decide⟩,⟨23906, by decide⟩,⟨23907, by decide⟩,⟨23908, by decide⟩,⟨23909, by decide⟩,⟨23910, by decide⟩,⟨23911, by decide⟩,⟨23912, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23785 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23785 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23785
