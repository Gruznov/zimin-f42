import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_29793`: IDs 29793 … 29920

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 29793 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_29793
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨29793, by decide⟩,⟨29794, by decide⟩,⟨29795, by decide⟩,⟨29796, by decide⟩,⟨29797, by decide⟩,⟨29798, by decide⟩,⟨29799, by decide⟩,⟨29800, by decide⟩,⟨29801, by decide⟩,⟨29802, by decide⟩,⟨29803, by decide⟩,⟨29804, by decide⟩,⟨29805, by decide⟩,⟨29806, by decide⟩,⟨29807, by decide⟩,⟨29808, by decide⟩]
def part1 : List (Fin 77381) := [⟨29809, by decide⟩,⟨29810, by decide⟩,⟨29811, by decide⟩,⟨29812, by decide⟩,⟨29813, by decide⟩,⟨29814, by decide⟩,⟨29815, by decide⟩,⟨29816, by decide⟩,⟨29817, by decide⟩,⟨29818, by decide⟩,⟨29819, by decide⟩,⟨29820, by decide⟩,⟨29821, by decide⟩,⟨29822, by decide⟩,⟨29823, by decide⟩,⟨29824, by decide⟩]
def part2 : List (Fin 77381) := [⟨29825, by decide⟩,⟨29826, by decide⟩,⟨29827, by decide⟩,⟨29828, by decide⟩,⟨29829, by decide⟩,⟨29830, by decide⟩,⟨29831, by decide⟩,⟨29832, by decide⟩,⟨29833, by decide⟩,⟨29834, by decide⟩,⟨29835, by decide⟩,⟨29836, by decide⟩,⟨29837, by decide⟩,⟨29838, by decide⟩,⟨29839, by decide⟩,⟨29840, by decide⟩]
def part3 : List (Fin 77381) := [⟨29841, by decide⟩,⟨29842, by decide⟩,⟨29843, by decide⟩,⟨29844, by decide⟩,⟨29845, by decide⟩,⟨29846, by decide⟩,⟨29847, by decide⟩,⟨29848, by decide⟩,⟨29849, by decide⟩,⟨29850, by decide⟩,⟨29851, by decide⟩,⟨29852, by decide⟩,⟨29853, by decide⟩,⟨29854, by decide⟩,⟨29855, by decide⟩,⟨29856, by decide⟩]
def part4 : List (Fin 77381) := [⟨29857, by decide⟩,⟨29858, by decide⟩,⟨29859, by decide⟩,⟨29860, by decide⟩,⟨29861, by decide⟩,⟨29862, by decide⟩,⟨29863, by decide⟩,⟨29864, by decide⟩,⟨29865, by decide⟩,⟨29866, by decide⟩,⟨29867, by decide⟩,⟨29868, by decide⟩,⟨29869, by decide⟩,⟨29870, by decide⟩,⟨29871, by decide⟩,⟨29872, by decide⟩]
def part5 : List (Fin 77381) := [⟨29873, by decide⟩,⟨29874, by decide⟩,⟨29875, by decide⟩,⟨29876, by decide⟩,⟨29877, by decide⟩,⟨29878, by decide⟩,⟨29879, by decide⟩,⟨29880, by decide⟩,⟨29881, by decide⟩,⟨29882, by decide⟩,⟨29883, by decide⟩,⟨29884, by decide⟩,⟨29885, by decide⟩,⟨29886, by decide⟩,⟨29887, by decide⟩,⟨29888, by decide⟩]
def part6 : List (Fin 77381) := [⟨29889, by decide⟩,⟨29890, by decide⟩,⟨29891, by decide⟩,⟨29892, by decide⟩,⟨29893, by decide⟩,⟨29894, by decide⟩,⟨29895, by decide⟩,⟨29896, by decide⟩,⟨29897, by decide⟩,⟨29898, by decide⟩,⟨29899, by decide⟩,⟨29900, by decide⟩,⟨29901, by decide⟩,⟨29902, by decide⟩,⟨29903, by decide⟩,⟨29904, by decide⟩]
def part7 : List (Fin 77381) := [⟨29905, by decide⟩,⟨29906, by decide⟩,⟨29907, by decide⟩,⟨29908, by decide⟩,⟨29909, by decide⟩,⟨29910, by decide⟩,⟨29911, by decide⟩,⟨29912, by decide⟩,⟨29913, by decide⟩,⟨29914, by decide⟩,⟨29915, by decide⟩,⟨29916, by decide⟩,⟨29917, by decide⟩,⟨29918, by decide⟩,⟨29919, by decide⟩,⟨29920, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 29793 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 29793 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_29793
