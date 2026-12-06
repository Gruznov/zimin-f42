import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20875`: IDs 20875 … 21002

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20875 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20875
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20875, by decide⟩,⟨20876, by decide⟩,⟨20877, by decide⟩,⟨20878, by decide⟩,⟨20879, by decide⟩,⟨20880, by decide⟩,⟨20881, by decide⟩,⟨20882, by decide⟩,⟨20883, by decide⟩,⟨20884, by decide⟩,⟨20885, by decide⟩,⟨20886, by decide⟩,⟨20887, by decide⟩,⟨20888, by decide⟩,⟨20889, by decide⟩,⟨20890, by decide⟩]
def part1 : List (Fin 77381) := [⟨20891, by decide⟩,⟨20892, by decide⟩,⟨20893, by decide⟩,⟨20894, by decide⟩,⟨20895, by decide⟩,⟨20896, by decide⟩,⟨20897, by decide⟩,⟨20898, by decide⟩,⟨20899, by decide⟩,⟨20900, by decide⟩,⟨20901, by decide⟩,⟨20902, by decide⟩,⟨20903, by decide⟩,⟨20904, by decide⟩,⟨20905, by decide⟩,⟨20906, by decide⟩]
def part2 : List (Fin 77381) := [⟨20907, by decide⟩,⟨20908, by decide⟩,⟨20909, by decide⟩,⟨20910, by decide⟩,⟨20911, by decide⟩,⟨20912, by decide⟩,⟨20913, by decide⟩,⟨20914, by decide⟩,⟨20915, by decide⟩,⟨20916, by decide⟩,⟨20917, by decide⟩,⟨20918, by decide⟩,⟨20919, by decide⟩,⟨20920, by decide⟩,⟨20921, by decide⟩,⟨20922, by decide⟩]
def part3 : List (Fin 77381) := [⟨20923, by decide⟩,⟨20924, by decide⟩,⟨20925, by decide⟩,⟨20926, by decide⟩,⟨20927, by decide⟩,⟨20928, by decide⟩,⟨20929, by decide⟩,⟨20930, by decide⟩,⟨20931, by decide⟩,⟨20932, by decide⟩,⟨20933, by decide⟩,⟨20934, by decide⟩,⟨20935, by decide⟩,⟨20936, by decide⟩,⟨20937, by decide⟩,⟨20938, by decide⟩]
def part4 : List (Fin 77381) := [⟨20939, by decide⟩,⟨20940, by decide⟩,⟨20941, by decide⟩,⟨20942, by decide⟩,⟨20943, by decide⟩,⟨20944, by decide⟩,⟨20945, by decide⟩,⟨20946, by decide⟩,⟨20947, by decide⟩,⟨20948, by decide⟩,⟨20949, by decide⟩,⟨20950, by decide⟩,⟨20951, by decide⟩,⟨20952, by decide⟩,⟨20953, by decide⟩,⟨20954, by decide⟩]
def part5 : List (Fin 77381) := [⟨20955, by decide⟩,⟨20956, by decide⟩,⟨20957, by decide⟩,⟨20958, by decide⟩,⟨20959, by decide⟩,⟨20960, by decide⟩,⟨20961, by decide⟩,⟨20962, by decide⟩,⟨20963, by decide⟩,⟨20964, by decide⟩,⟨20965, by decide⟩,⟨20966, by decide⟩,⟨20967, by decide⟩,⟨20968, by decide⟩,⟨20969, by decide⟩,⟨20970, by decide⟩]
def part6 : List (Fin 77381) := [⟨20971, by decide⟩,⟨20972, by decide⟩,⟨20973, by decide⟩,⟨20974, by decide⟩,⟨20975, by decide⟩,⟨20976, by decide⟩,⟨20977, by decide⟩,⟨20978, by decide⟩,⟨20979, by decide⟩,⟨20980, by decide⟩,⟨20981, by decide⟩,⟨20982, by decide⟩,⟨20983, by decide⟩,⟨20984, by decide⟩,⟨20985, by decide⟩,⟨20986, by decide⟩]
def part7 : List (Fin 77381) := [⟨20987, by decide⟩,⟨20988, by decide⟩,⟨20989, by decide⟩,⟨20990, by decide⟩,⟨20991, by decide⟩,⟨20992, by decide⟩,⟨20993, by decide⟩,⟨20994, by decide⟩,⟨20995, by decide⟩,⟨20996, by decide⟩,⟨20997, by decide⟩,⟨20998, by decide⟩,⟨20999, by decide⟩,⟨21000, by decide⟩,⟨21001, by decide⟩,⟨21002, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20875 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20875 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20875
