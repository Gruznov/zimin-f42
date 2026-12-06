import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N26_76853`: IDs 76853 … 76980

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76853 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N26_76853
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76853, by decide⟩,⟨76854, by decide⟩,⟨76855, by decide⟩,⟨76856, by decide⟩,⟨76857, by decide⟩,⟨76858, by decide⟩,⟨76859, by decide⟩,⟨76860, by decide⟩,⟨76861, by decide⟩,⟨76862, by decide⟩,⟨76863, by decide⟩,⟨76864, by decide⟩,⟨76865, by decide⟩,⟨76866, by decide⟩,⟨76867, by decide⟩,⟨76868, by decide⟩]
def part1 : List (Fin 77381) := [⟨76869, by decide⟩,⟨76870, by decide⟩,⟨76871, by decide⟩,⟨76872, by decide⟩,⟨76873, by decide⟩,⟨76874, by decide⟩,⟨76875, by decide⟩,⟨76876, by decide⟩,⟨76877, by decide⟩,⟨76878, by decide⟩,⟨76879, by decide⟩,⟨76880, by decide⟩,⟨76881, by decide⟩,⟨76882, by decide⟩,⟨76883, by decide⟩,⟨76884, by decide⟩]
def part2 : List (Fin 77381) := [⟨76885, by decide⟩,⟨76886, by decide⟩,⟨76887, by decide⟩,⟨76888, by decide⟩,⟨76889, by decide⟩,⟨76890, by decide⟩,⟨76891, by decide⟩,⟨76892, by decide⟩,⟨76893, by decide⟩,⟨76894, by decide⟩,⟨76895, by decide⟩,⟨76896, by decide⟩,⟨76897, by decide⟩,⟨76898, by decide⟩,⟨76899, by decide⟩,⟨76900, by decide⟩]
def part3 : List (Fin 77381) := [⟨76901, by decide⟩,⟨76902, by decide⟩,⟨76903, by decide⟩,⟨76904, by decide⟩,⟨76905, by decide⟩,⟨76906, by decide⟩,⟨76907, by decide⟩,⟨76908, by decide⟩,⟨76909, by decide⟩,⟨76910, by decide⟩,⟨76911, by decide⟩,⟨76912, by decide⟩,⟨76913, by decide⟩,⟨76914, by decide⟩,⟨76915, by decide⟩,⟨76916, by decide⟩]
def part4 : List (Fin 77381) := [⟨76917, by decide⟩,⟨76918, by decide⟩,⟨76919, by decide⟩,⟨76920, by decide⟩,⟨76921, by decide⟩,⟨76922, by decide⟩,⟨76923, by decide⟩,⟨76924, by decide⟩,⟨76925, by decide⟩,⟨76926, by decide⟩,⟨76927, by decide⟩,⟨76928, by decide⟩,⟨76929, by decide⟩,⟨76930, by decide⟩,⟨76931, by decide⟩,⟨76932, by decide⟩]
def part5 : List (Fin 77381) := [⟨76933, by decide⟩,⟨76934, by decide⟩,⟨76935, by decide⟩,⟨76936, by decide⟩,⟨76937, by decide⟩,⟨76938, by decide⟩,⟨76939, by decide⟩,⟨76940, by decide⟩,⟨76941, by decide⟩,⟨76942, by decide⟩,⟨76943, by decide⟩,⟨76944, by decide⟩,⟨76945, by decide⟩,⟨76946, by decide⟩,⟨76947, by decide⟩,⟨76948, by decide⟩]
def part6 : List (Fin 77381) := [⟨76949, by decide⟩,⟨76950, by decide⟩,⟨76951, by decide⟩,⟨76952, by decide⟩,⟨76953, by decide⟩,⟨76954, by decide⟩,⟨76955, by decide⟩,⟨76956, by decide⟩,⟨76957, by decide⟩,⟨76958, by decide⟩,⟨76959, by decide⟩,⟨76960, by decide⟩,⟨76961, by decide⟩,⟨76962, by decide⟩,⟨76963, by decide⟩,⟨76964, by decide⟩]
def part7 : List (Fin 77381) := [⟨76965, by decide⟩,⟨76966, by decide⟩,⟨76967, by decide⟩,⟨76968, by decide⟩,⟨76969, by decide⟩,⟨76970, by decide⟩,⟨76971, by decide⟩,⟨76972, by decide⟩,⟨76973, by decide⟩,⟨76974, by decide⟩,⟨76975, by decide⟩,⟨76976, by decide⟩,⟨76977, by decide⟩,⟨76978, by decide⟩,⟨76979, by decide⟩,⟨76980, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76853 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76853 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N26_76853
