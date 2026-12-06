import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_18827`: IDs 18827 … 18954

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 18827 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_18827
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨18827, by decide⟩,⟨18828, by decide⟩,⟨18829, by decide⟩,⟨18830, by decide⟩,⟨18831, by decide⟩,⟨18832, by decide⟩,⟨18833, by decide⟩,⟨18834, by decide⟩,⟨18835, by decide⟩,⟨18836, by decide⟩,⟨18837, by decide⟩,⟨18838, by decide⟩,⟨18839, by decide⟩,⟨18840, by decide⟩,⟨18841, by decide⟩,⟨18842, by decide⟩]
def part1 : List (Fin 77381) := [⟨18843, by decide⟩,⟨18844, by decide⟩,⟨18845, by decide⟩,⟨18846, by decide⟩,⟨18847, by decide⟩,⟨18848, by decide⟩,⟨18849, by decide⟩,⟨18850, by decide⟩,⟨18851, by decide⟩,⟨18852, by decide⟩,⟨18853, by decide⟩,⟨18854, by decide⟩,⟨18855, by decide⟩,⟨18856, by decide⟩,⟨18857, by decide⟩,⟨18858, by decide⟩]
def part2 : List (Fin 77381) := [⟨18859, by decide⟩,⟨18860, by decide⟩,⟨18861, by decide⟩,⟨18862, by decide⟩,⟨18863, by decide⟩,⟨18864, by decide⟩,⟨18865, by decide⟩,⟨18866, by decide⟩,⟨18867, by decide⟩,⟨18868, by decide⟩,⟨18869, by decide⟩,⟨18870, by decide⟩,⟨18871, by decide⟩,⟨18872, by decide⟩,⟨18873, by decide⟩,⟨18874, by decide⟩]
def part3 : List (Fin 77381) := [⟨18875, by decide⟩,⟨18876, by decide⟩,⟨18877, by decide⟩,⟨18878, by decide⟩,⟨18879, by decide⟩,⟨18880, by decide⟩,⟨18881, by decide⟩,⟨18882, by decide⟩,⟨18883, by decide⟩,⟨18884, by decide⟩,⟨18885, by decide⟩,⟨18886, by decide⟩,⟨18887, by decide⟩,⟨18888, by decide⟩,⟨18889, by decide⟩,⟨18890, by decide⟩]
def part4 : List (Fin 77381) := [⟨18891, by decide⟩,⟨18892, by decide⟩,⟨18893, by decide⟩,⟨18894, by decide⟩,⟨18895, by decide⟩,⟨18896, by decide⟩,⟨18897, by decide⟩,⟨18898, by decide⟩,⟨18899, by decide⟩,⟨18900, by decide⟩,⟨18901, by decide⟩,⟨18902, by decide⟩,⟨18903, by decide⟩,⟨18904, by decide⟩,⟨18905, by decide⟩,⟨18906, by decide⟩]
def part5 : List (Fin 77381) := [⟨18907, by decide⟩,⟨18908, by decide⟩,⟨18909, by decide⟩,⟨18910, by decide⟩,⟨18911, by decide⟩,⟨18912, by decide⟩,⟨18913, by decide⟩,⟨18914, by decide⟩,⟨18915, by decide⟩,⟨18916, by decide⟩,⟨18917, by decide⟩,⟨18918, by decide⟩,⟨18919, by decide⟩,⟨18920, by decide⟩,⟨18921, by decide⟩,⟨18922, by decide⟩]
def part6 : List (Fin 77381) := [⟨18923, by decide⟩,⟨18924, by decide⟩,⟨18925, by decide⟩,⟨18926, by decide⟩,⟨18927, by decide⟩,⟨18928, by decide⟩,⟨18929, by decide⟩,⟨18930, by decide⟩,⟨18931, by decide⟩,⟨18932, by decide⟩,⟨18933, by decide⟩,⟨18934, by decide⟩,⟨18935, by decide⟩,⟨18936, by decide⟩,⟨18937, by decide⟩,⟨18938, by decide⟩]
def part7 : List (Fin 77381) := [⟨18939, by decide⟩,⟨18940, by decide⟩,⟨18941, by decide⟩,⟨18942, by decide⟩,⟨18943, by decide⟩,⟨18944, by decide⟩,⟨18945, by decide⟩,⟨18946, by decide⟩,⟨18947, by decide⟩,⟨18948, by decide⟩,⟨18949, by decide⟩,⟨18950, by decide⟩,⟨18951, by decide⟩,⟨18952, by decide⟩,⟨18953, by decide⟩,⟨18954, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 18827 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 18827 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_18827
