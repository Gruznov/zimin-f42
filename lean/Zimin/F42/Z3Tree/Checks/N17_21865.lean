import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_21865`: IDs 21865 … 21992

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21865 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_21865
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21865, by decide⟩,⟨21866, by decide⟩,⟨21867, by decide⟩,⟨21868, by decide⟩,⟨21869, by decide⟩,⟨21870, by decide⟩,⟨21871, by decide⟩,⟨21872, by decide⟩,⟨21873, by decide⟩,⟨21874, by decide⟩,⟨21875, by decide⟩,⟨21876, by decide⟩,⟨21877, by decide⟩,⟨21878, by decide⟩,⟨21879, by decide⟩,⟨21880, by decide⟩]
def part1 : List (Fin 77381) := [⟨21881, by decide⟩,⟨21882, by decide⟩,⟨21883, by decide⟩,⟨21884, by decide⟩,⟨21885, by decide⟩,⟨21886, by decide⟩,⟨21887, by decide⟩,⟨21888, by decide⟩,⟨21889, by decide⟩,⟨21890, by decide⟩,⟨21891, by decide⟩,⟨21892, by decide⟩,⟨21893, by decide⟩,⟨21894, by decide⟩,⟨21895, by decide⟩,⟨21896, by decide⟩]
def part2 : List (Fin 77381) := [⟨21897, by decide⟩,⟨21898, by decide⟩,⟨21899, by decide⟩,⟨21900, by decide⟩,⟨21901, by decide⟩,⟨21902, by decide⟩,⟨21903, by decide⟩,⟨21904, by decide⟩,⟨21905, by decide⟩,⟨21906, by decide⟩,⟨21907, by decide⟩,⟨21908, by decide⟩,⟨21909, by decide⟩,⟨21910, by decide⟩,⟨21911, by decide⟩,⟨21912, by decide⟩]
def part3 : List (Fin 77381) := [⟨21913, by decide⟩,⟨21914, by decide⟩,⟨21915, by decide⟩,⟨21916, by decide⟩,⟨21917, by decide⟩,⟨21918, by decide⟩,⟨21919, by decide⟩,⟨21920, by decide⟩,⟨21921, by decide⟩,⟨21922, by decide⟩,⟨21923, by decide⟩,⟨21924, by decide⟩,⟨21925, by decide⟩,⟨21926, by decide⟩,⟨21927, by decide⟩,⟨21928, by decide⟩]
def part4 : List (Fin 77381) := [⟨21929, by decide⟩,⟨21930, by decide⟩,⟨21931, by decide⟩,⟨21932, by decide⟩,⟨21933, by decide⟩,⟨21934, by decide⟩,⟨21935, by decide⟩,⟨21936, by decide⟩,⟨21937, by decide⟩,⟨21938, by decide⟩,⟨21939, by decide⟩,⟨21940, by decide⟩,⟨21941, by decide⟩,⟨21942, by decide⟩,⟨21943, by decide⟩,⟨21944, by decide⟩]
def part5 : List (Fin 77381) := [⟨21945, by decide⟩,⟨21946, by decide⟩,⟨21947, by decide⟩,⟨21948, by decide⟩,⟨21949, by decide⟩,⟨21950, by decide⟩,⟨21951, by decide⟩,⟨21952, by decide⟩,⟨21953, by decide⟩,⟨21954, by decide⟩,⟨21955, by decide⟩,⟨21956, by decide⟩,⟨21957, by decide⟩,⟨21958, by decide⟩,⟨21959, by decide⟩,⟨21960, by decide⟩]
def part6 : List (Fin 77381) := [⟨21961, by decide⟩,⟨21962, by decide⟩,⟨21963, by decide⟩,⟨21964, by decide⟩,⟨21965, by decide⟩,⟨21966, by decide⟩,⟨21967, by decide⟩,⟨21968, by decide⟩,⟨21969, by decide⟩,⟨21970, by decide⟩,⟨21971, by decide⟩,⟨21972, by decide⟩,⟨21973, by decide⟩,⟨21974, by decide⟩,⟨21975, by decide⟩,⟨21976, by decide⟩]
def part7 : List (Fin 77381) := [⟨21977, by decide⟩,⟨21978, by decide⟩,⟨21979, by decide⟩,⟨21980, by decide⟩,⟨21981, by decide⟩,⟨21982, by decide⟩,⟨21983, by decide⟩,⟨21984, by decide⟩,⟨21985, by decide⟩,⟨21986, by decide⟩,⟨21987, by decide⟩,⟨21988, by decide⟩,⟨21989, by decide⟩,⟨21990, by decide⟩,⟨21991, by decide⟩,⟨21992, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21865 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21865 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_21865
