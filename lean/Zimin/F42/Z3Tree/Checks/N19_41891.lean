import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_41891`: IDs 41891 … 42018

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 41891 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_41891
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨41891, by decide⟩,⟨41892, by decide⟩,⟨41893, by decide⟩,⟨41894, by decide⟩,⟨41895, by decide⟩,⟨41896, by decide⟩,⟨41897, by decide⟩,⟨41898, by decide⟩,⟨41899, by decide⟩,⟨41900, by decide⟩,⟨41901, by decide⟩,⟨41902, by decide⟩,⟨41903, by decide⟩,⟨41904, by decide⟩,⟨41905, by decide⟩,⟨41906, by decide⟩]
def part1 : List (Fin 77381) := [⟨41907, by decide⟩,⟨41908, by decide⟩,⟨41909, by decide⟩,⟨41910, by decide⟩,⟨41911, by decide⟩,⟨41912, by decide⟩,⟨41913, by decide⟩,⟨41914, by decide⟩,⟨41915, by decide⟩,⟨41916, by decide⟩,⟨41917, by decide⟩,⟨41918, by decide⟩,⟨41919, by decide⟩,⟨41920, by decide⟩,⟨41921, by decide⟩,⟨41922, by decide⟩]
def part2 : List (Fin 77381) := [⟨41923, by decide⟩,⟨41924, by decide⟩,⟨41925, by decide⟩,⟨41926, by decide⟩,⟨41927, by decide⟩,⟨41928, by decide⟩,⟨41929, by decide⟩,⟨41930, by decide⟩,⟨41931, by decide⟩,⟨41932, by decide⟩,⟨41933, by decide⟩,⟨41934, by decide⟩,⟨41935, by decide⟩,⟨41936, by decide⟩,⟨41937, by decide⟩,⟨41938, by decide⟩]
def part3 : List (Fin 77381) := [⟨41939, by decide⟩,⟨41940, by decide⟩,⟨41941, by decide⟩,⟨41942, by decide⟩,⟨41943, by decide⟩,⟨41944, by decide⟩,⟨41945, by decide⟩,⟨41946, by decide⟩,⟨41947, by decide⟩,⟨41948, by decide⟩,⟨41949, by decide⟩,⟨41950, by decide⟩,⟨41951, by decide⟩,⟨41952, by decide⟩,⟨41953, by decide⟩,⟨41954, by decide⟩]
def part4 : List (Fin 77381) := [⟨41955, by decide⟩,⟨41956, by decide⟩,⟨41957, by decide⟩,⟨41958, by decide⟩,⟨41959, by decide⟩,⟨41960, by decide⟩,⟨41961, by decide⟩,⟨41962, by decide⟩,⟨41963, by decide⟩,⟨41964, by decide⟩,⟨41965, by decide⟩,⟨41966, by decide⟩,⟨41967, by decide⟩,⟨41968, by decide⟩,⟨41969, by decide⟩,⟨41970, by decide⟩]
def part5 : List (Fin 77381) := [⟨41971, by decide⟩,⟨41972, by decide⟩,⟨41973, by decide⟩,⟨41974, by decide⟩,⟨41975, by decide⟩,⟨41976, by decide⟩,⟨41977, by decide⟩,⟨41978, by decide⟩,⟨41979, by decide⟩,⟨41980, by decide⟩,⟨41981, by decide⟩,⟨41982, by decide⟩,⟨41983, by decide⟩,⟨41984, by decide⟩,⟨41985, by decide⟩,⟨41986, by decide⟩]
def part6 : List (Fin 77381) := [⟨41987, by decide⟩,⟨41988, by decide⟩,⟨41989, by decide⟩,⟨41990, by decide⟩,⟨41991, by decide⟩,⟨41992, by decide⟩,⟨41993, by decide⟩,⟨41994, by decide⟩,⟨41995, by decide⟩,⟨41996, by decide⟩,⟨41997, by decide⟩,⟨41998, by decide⟩,⟨41999, by decide⟩,⟨42000, by decide⟩,⟨42001, by decide⟩,⟨42002, by decide⟩]
def part7 : List (Fin 77381) := [⟨42003, by decide⟩,⟨42004, by decide⟩,⟨42005, by decide⟩,⟨42006, by decide⟩,⟨42007, by decide⟩,⟨42008, by decide⟩,⟨42009, by decide⟩,⟨42010, by decide⟩,⟨42011, by decide⟩,⟨42012, by decide⟩,⟨42013, by decide⟩,⟨42014, by decide⟩,⟨42015, by decide⟩,⟨42016, by decide⟩,⟨42017, by decide⟩,⟨42018, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 41891 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 41891 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_41891
