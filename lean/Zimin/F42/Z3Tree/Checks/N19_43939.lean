import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_43939`: IDs 43939 … 44066

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 43939 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_43939
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨43939, by decide⟩,⟨43940, by decide⟩,⟨43941, by decide⟩,⟨43942, by decide⟩,⟨43943, by decide⟩,⟨43944, by decide⟩,⟨43945, by decide⟩,⟨43946, by decide⟩,⟨43947, by decide⟩,⟨43948, by decide⟩,⟨43949, by decide⟩,⟨43950, by decide⟩,⟨43951, by decide⟩,⟨43952, by decide⟩,⟨43953, by decide⟩,⟨43954, by decide⟩]
def part1 : List (Fin 77381) := [⟨43955, by decide⟩,⟨43956, by decide⟩,⟨43957, by decide⟩,⟨43958, by decide⟩,⟨43959, by decide⟩,⟨43960, by decide⟩,⟨43961, by decide⟩,⟨43962, by decide⟩,⟨43963, by decide⟩,⟨43964, by decide⟩,⟨43965, by decide⟩,⟨43966, by decide⟩,⟨43967, by decide⟩,⟨43968, by decide⟩,⟨43969, by decide⟩,⟨43970, by decide⟩]
def part2 : List (Fin 77381) := [⟨43971, by decide⟩,⟨43972, by decide⟩,⟨43973, by decide⟩,⟨43974, by decide⟩,⟨43975, by decide⟩,⟨43976, by decide⟩,⟨43977, by decide⟩,⟨43978, by decide⟩,⟨43979, by decide⟩,⟨43980, by decide⟩,⟨43981, by decide⟩,⟨43982, by decide⟩,⟨43983, by decide⟩,⟨43984, by decide⟩,⟨43985, by decide⟩,⟨43986, by decide⟩]
def part3 : List (Fin 77381) := [⟨43987, by decide⟩,⟨43988, by decide⟩,⟨43989, by decide⟩,⟨43990, by decide⟩,⟨43991, by decide⟩,⟨43992, by decide⟩,⟨43993, by decide⟩,⟨43994, by decide⟩,⟨43995, by decide⟩,⟨43996, by decide⟩,⟨43997, by decide⟩,⟨43998, by decide⟩,⟨43999, by decide⟩,⟨44000, by decide⟩,⟨44001, by decide⟩,⟨44002, by decide⟩]
def part4 : List (Fin 77381) := [⟨44003, by decide⟩,⟨44004, by decide⟩,⟨44005, by decide⟩,⟨44006, by decide⟩,⟨44007, by decide⟩,⟨44008, by decide⟩,⟨44009, by decide⟩,⟨44010, by decide⟩,⟨44011, by decide⟩,⟨44012, by decide⟩,⟨44013, by decide⟩,⟨44014, by decide⟩,⟨44015, by decide⟩,⟨44016, by decide⟩,⟨44017, by decide⟩,⟨44018, by decide⟩]
def part5 : List (Fin 77381) := [⟨44019, by decide⟩,⟨44020, by decide⟩,⟨44021, by decide⟩,⟨44022, by decide⟩,⟨44023, by decide⟩,⟨44024, by decide⟩,⟨44025, by decide⟩,⟨44026, by decide⟩,⟨44027, by decide⟩,⟨44028, by decide⟩,⟨44029, by decide⟩,⟨44030, by decide⟩,⟨44031, by decide⟩,⟨44032, by decide⟩,⟨44033, by decide⟩,⟨44034, by decide⟩]
def part6 : List (Fin 77381) := [⟨44035, by decide⟩,⟨44036, by decide⟩,⟨44037, by decide⟩,⟨44038, by decide⟩,⟨44039, by decide⟩,⟨44040, by decide⟩,⟨44041, by decide⟩,⟨44042, by decide⟩,⟨44043, by decide⟩,⟨44044, by decide⟩,⟨44045, by decide⟩,⟨44046, by decide⟩,⟨44047, by decide⟩,⟨44048, by decide⟩,⟨44049, by decide⟩,⟨44050, by decide⟩]
def part7 : List (Fin 77381) := [⟨44051, by decide⟩,⟨44052, by decide⟩,⟨44053, by decide⟩,⟨44054, by decide⟩,⟨44055, by decide⟩,⟨44056, by decide⟩,⟨44057, by decide⟩,⟨44058, by decide⟩,⟨44059, by decide⟩,⟨44060, by decide⟩,⟨44061, by decide⟩,⟨44062, by decide⟩,⟨44063, by decide⟩,⟨44064, by decide⟩,⟨44065, by decide⟩,⟨44066, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 43939 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 43939 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_43939
