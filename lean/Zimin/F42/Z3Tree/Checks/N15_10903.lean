import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_10903`: IDs 10903 … 11030

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10903 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_10903
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10903, by decide⟩,⟨10904, by decide⟩,⟨10905, by decide⟩,⟨10906, by decide⟩,⟨10907, by decide⟩,⟨10908, by decide⟩,⟨10909, by decide⟩,⟨10910, by decide⟩,⟨10911, by decide⟩,⟨10912, by decide⟩,⟨10913, by decide⟩,⟨10914, by decide⟩,⟨10915, by decide⟩,⟨10916, by decide⟩,⟨10917, by decide⟩,⟨10918, by decide⟩]
def part1 : List (Fin 77381) := [⟨10919, by decide⟩,⟨10920, by decide⟩,⟨10921, by decide⟩,⟨10922, by decide⟩,⟨10923, by decide⟩,⟨10924, by decide⟩,⟨10925, by decide⟩,⟨10926, by decide⟩,⟨10927, by decide⟩,⟨10928, by decide⟩,⟨10929, by decide⟩,⟨10930, by decide⟩,⟨10931, by decide⟩,⟨10932, by decide⟩,⟨10933, by decide⟩,⟨10934, by decide⟩]
def part2 : List (Fin 77381) := [⟨10935, by decide⟩,⟨10936, by decide⟩,⟨10937, by decide⟩,⟨10938, by decide⟩,⟨10939, by decide⟩,⟨10940, by decide⟩,⟨10941, by decide⟩,⟨10942, by decide⟩,⟨10943, by decide⟩,⟨10944, by decide⟩,⟨10945, by decide⟩,⟨10946, by decide⟩,⟨10947, by decide⟩,⟨10948, by decide⟩,⟨10949, by decide⟩,⟨10950, by decide⟩]
def part3 : List (Fin 77381) := [⟨10951, by decide⟩,⟨10952, by decide⟩,⟨10953, by decide⟩,⟨10954, by decide⟩,⟨10955, by decide⟩,⟨10956, by decide⟩,⟨10957, by decide⟩,⟨10958, by decide⟩,⟨10959, by decide⟩,⟨10960, by decide⟩,⟨10961, by decide⟩,⟨10962, by decide⟩,⟨10963, by decide⟩,⟨10964, by decide⟩,⟨10965, by decide⟩,⟨10966, by decide⟩]
def part4 : List (Fin 77381) := [⟨10967, by decide⟩,⟨10968, by decide⟩,⟨10969, by decide⟩,⟨10970, by decide⟩,⟨10971, by decide⟩,⟨10972, by decide⟩,⟨10973, by decide⟩,⟨10974, by decide⟩,⟨10975, by decide⟩,⟨10976, by decide⟩,⟨10977, by decide⟩,⟨10978, by decide⟩,⟨10979, by decide⟩,⟨10980, by decide⟩,⟨10981, by decide⟩,⟨10982, by decide⟩]
def part5 : List (Fin 77381) := [⟨10983, by decide⟩,⟨10984, by decide⟩,⟨10985, by decide⟩,⟨10986, by decide⟩,⟨10987, by decide⟩,⟨10988, by decide⟩,⟨10989, by decide⟩,⟨10990, by decide⟩,⟨10991, by decide⟩,⟨10992, by decide⟩,⟨10993, by decide⟩,⟨10994, by decide⟩,⟨10995, by decide⟩,⟨10996, by decide⟩,⟨10997, by decide⟩,⟨10998, by decide⟩]
def part6 : List (Fin 77381) := [⟨10999, by decide⟩,⟨11000, by decide⟩,⟨11001, by decide⟩,⟨11002, by decide⟩,⟨11003, by decide⟩,⟨11004, by decide⟩,⟨11005, by decide⟩,⟨11006, by decide⟩,⟨11007, by decide⟩,⟨11008, by decide⟩,⟨11009, by decide⟩,⟨11010, by decide⟩,⟨11011, by decide⟩,⟨11012, by decide⟩,⟨11013, by decide⟩,⟨11014, by decide⟩]
def part7 : List (Fin 77381) := [⟨11015, by decide⟩,⟨11016, by decide⟩,⟨11017, by decide⟩,⟨11018, by decide⟩,⟨11019, by decide⟩,⟨11020, by decide⟩,⟨11021, by decide⟩,⟨11022, by decide⟩,⟨11023, by decide⟩,⟨11024, by decide⟩,⟨11025, by decide⟩,⟨11026, by decide⟩,⟨11027, by decide⟩,⟨11028, by decide⟩,⟨11029, by decide⟩,⟨11030, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10903 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10903 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_10903
