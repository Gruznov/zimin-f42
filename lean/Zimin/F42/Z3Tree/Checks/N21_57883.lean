import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57883`: IDs 57883 … 58010

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57883 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57883
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57883, by decide⟩,⟨57884, by decide⟩,⟨57885, by decide⟩,⟨57886, by decide⟩,⟨57887, by decide⟩,⟨57888, by decide⟩,⟨57889, by decide⟩,⟨57890, by decide⟩,⟨57891, by decide⟩,⟨57892, by decide⟩,⟨57893, by decide⟩,⟨57894, by decide⟩,⟨57895, by decide⟩,⟨57896, by decide⟩,⟨57897, by decide⟩,⟨57898, by decide⟩]
def part1 : List (Fin 77381) := [⟨57899, by decide⟩,⟨57900, by decide⟩,⟨57901, by decide⟩,⟨57902, by decide⟩,⟨57903, by decide⟩,⟨57904, by decide⟩,⟨57905, by decide⟩,⟨57906, by decide⟩,⟨57907, by decide⟩,⟨57908, by decide⟩,⟨57909, by decide⟩,⟨57910, by decide⟩,⟨57911, by decide⟩,⟨57912, by decide⟩,⟨57913, by decide⟩,⟨57914, by decide⟩]
def part2 : List (Fin 77381) := [⟨57915, by decide⟩,⟨57916, by decide⟩,⟨57917, by decide⟩,⟨57918, by decide⟩,⟨57919, by decide⟩,⟨57920, by decide⟩,⟨57921, by decide⟩,⟨57922, by decide⟩,⟨57923, by decide⟩,⟨57924, by decide⟩,⟨57925, by decide⟩,⟨57926, by decide⟩,⟨57927, by decide⟩,⟨57928, by decide⟩,⟨57929, by decide⟩,⟨57930, by decide⟩]
def part3 : List (Fin 77381) := [⟨57931, by decide⟩,⟨57932, by decide⟩,⟨57933, by decide⟩,⟨57934, by decide⟩,⟨57935, by decide⟩,⟨57936, by decide⟩,⟨57937, by decide⟩,⟨57938, by decide⟩,⟨57939, by decide⟩,⟨57940, by decide⟩,⟨57941, by decide⟩,⟨57942, by decide⟩,⟨57943, by decide⟩,⟨57944, by decide⟩,⟨57945, by decide⟩,⟨57946, by decide⟩]
def part4 : List (Fin 77381) := [⟨57947, by decide⟩,⟨57948, by decide⟩,⟨57949, by decide⟩,⟨57950, by decide⟩,⟨57951, by decide⟩,⟨57952, by decide⟩,⟨57953, by decide⟩,⟨57954, by decide⟩,⟨57955, by decide⟩,⟨57956, by decide⟩,⟨57957, by decide⟩,⟨57958, by decide⟩,⟨57959, by decide⟩,⟨57960, by decide⟩,⟨57961, by decide⟩,⟨57962, by decide⟩]
def part5 : List (Fin 77381) := [⟨57963, by decide⟩,⟨57964, by decide⟩,⟨57965, by decide⟩,⟨57966, by decide⟩,⟨57967, by decide⟩,⟨57968, by decide⟩,⟨57969, by decide⟩,⟨57970, by decide⟩,⟨57971, by decide⟩,⟨57972, by decide⟩,⟨57973, by decide⟩,⟨57974, by decide⟩,⟨57975, by decide⟩,⟨57976, by decide⟩,⟨57977, by decide⟩,⟨57978, by decide⟩]
def part6 : List (Fin 77381) := [⟨57979, by decide⟩,⟨57980, by decide⟩,⟨57981, by decide⟩,⟨57982, by decide⟩,⟨57983, by decide⟩,⟨57984, by decide⟩,⟨57985, by decide⟩,⟨57986, by decide⟩,⟨57987, by decide⟩,⟨57988, by decide⟩,⟨57989, by decide⟩,⟨57990, by decide⟩,⟨57991, by decide⟩,⟨57992, by decide⟩,⟨57993, by decide⟩,⟨57994, by decide⟩]
def part7 : List (Fin 77381) := [⟨57995, by decide⟩,⟨57996, by decide⟩,⟨57997, by decide⟩,⟨57998, by decide⟩,⟨57999, by decide⟩,⟨58000, by decide⟩,⟨58001, by decide⟩,⟨58002, by decide⟩,⟨58003, by decide⟩,⟨58004, by decide⟩,⟨58005, by decide⟩,⟨58006, by decide⟩,⟨58007, by decide⟩,⟨58008, by decide⟩,⟨58009, by decide⟩,⟨58010, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57883 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57883 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57883
