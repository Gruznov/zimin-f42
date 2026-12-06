import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_46803`: IDs 46803 … 46930

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46803 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_46803
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46803, by decide⟩,⟨46804, by decide⟩,⟨46805, by decide⟩,⟨46806, by decide⟩,⟨46807, by decide⟩,⟨46808, by decide⟩,⟨46809, by decide⟩,⟨46810, by decide⟩,⟨46811, by decide⟩,⟨46812, by decide⟩,⟨46813, by decide⟩,⟨46814, by decide⟩,⟨46815, by decide⟩,⟨46816, by decide⟩,⟨46817, by decide⟩,⟨46818, by decide⟩]
def part1 : List (Fin 77381) := [⟨46819, by decide⟩,⟨46820, by decide⟩,⟨46821, by decide⟩,⟨46822, by decide⟩,⟨46823, by decide⟩,⟨46824, by decide⟩,⟨46825, by decide⟩,⟨46826, by decide⟩,⟨46827, by decide⟩,⟨46828, by decide⟩,⟨46829, by decide⟩,⟨46830, by decide⟩,⟨46831, by decide⟩,⟨46832, by decide⟩,⟨46833, by decide⟩,⟨46834, by decide⟩]
def part2 : List (Fin 77381) := [⟨46835, by decide⟩,⟨46836, by decide⟩,⟨46837, by decide⟩,⟨46838, by decide⟩,⟨46839, by decide⟩,⟨46840, by decide⟩,⟨46841, by decide⟩,⟨46842, by decide⟩,⟨46843, by decide⟩,⟨46844, by decide⟩,⟨46845, by decide⟩,⟨46846, by decide⟩,⟨46847, by decide⟩,⟨46848, by decide⟩,⟨46849, by decide⟩,⟨46850, by decide⟩]
def part3 : List (Fin 77381) := [⟨46851, by decide⟩,⟨46852, by decide⟩,⟨46853, by decide⟩,⟨46854, by decide⟩,⟨46855, by decide⟩,⟨46856, by decide⟩,⟨46857, by decide⟩,⟨46858, by decide⟩,⟨46859, by decide⟩,⟨46860, by decide⟩,⟨46861, by decide⟩,⟨46862, by decide⟩,⟨46863, by decide⟩,⟨46864, by decide⟩,⟨46865, by decide⟩,⟨46866, by decide⟩]
def part4 : List (Fin 77381) := [⟨46867, by decide⟩,⟨46868, by decide⟩,⟨46869, by decide⟩,⟨46870, by decide⟩,⟨46871, by decide⟩,⟨46872, by decide⟩,⟨46873, by decide⟩,⟨46874, by decide⟩,⟨46875, by decide⟩,⟨46876, by decide⟩,⟨46877, by decide⟩,⟨46878, by decide⟩,⟨46879, by decide⟩,⟨46880, by decide⟩,⟨46881, by decide⟩,⟨46882, by decide⟩]
def part5 : List (Fin 77381) := [⟨46883, by decide⟩,⟨46884, by decide⟩,⟨46885, by decide⟩,⟨46886, by decide⟩,⟨46887, by decide⟩,⟨46888, by decide⟩,⟨46889, by decide⟩,⟨46890, by decide⟩,⟨46891, by decide⟩,⟨46892, by decide⟩,⟨46893, by decide⟩,⟨46894, by decide⟩,⟨46895, by decide⟩,⟨46896, by decide⟩,⟨46897, by decide⟩,⟨46898, by decide⟩]
def part6 : List (Fin 77381) := [⟨46899, by decide⟩,⟨46900, by decide⟩,⟨46901, by decide⟩,⟨46902, by decide⟩,⟨46903, by decide⟩,⟨46904, by decide⟩,⟨46905, by decide⟩,⟨46906, by decide⟩,⟨46907, by decide⟩,⟨46908, by decide⟩,⟨46909, by decide⟩,⟨46910, by decide⟩,⟨46911, by decide⟩,⟨46912, by decide⟩,⟨46913, by decide⟩,⟨46914, by decide⟩]
def part7 : List (Fin 77381) := [⟨46915, by decide⟩,⟨46916, by decide⟩,⟨46917, by decide⟩,⟨46918, by decide⟩,⟨46919, by decide⟩,⟨46920, by decide⟩,⟨46921, by decide⟩,⟨46922, by decide⟩,⟨46923, by decide⟩,⟨46924, by decide⟩,⟨46925, by decide⟩,⟨46926, by decide⟩,⟨46927, by decide⟩,⟨46928, by decide⟩,⟨46929, by decide⟩,⟨46930, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46803 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46803 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_46803
