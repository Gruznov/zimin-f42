import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42915`: IDs 42915 … 43042

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42915 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42915
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42915, by decide⟩,⟨42916, by decide⟩,⟨42917, by decide⟩,⟨42918, by decide⟩,⟨42919, by decide⟩,⟨42920, by decide⟩,⟨42921, by decide⟩,⟨42922, by decide⟩,⟨42923, by decide⟩,⟨42924, by decide⟩,⟨42925, by decide⟩,⟨42926, by decide⟩,⟨42927, by decide⟩,⟨42928, by decide⟩,⟨42929, by decide⟩,⟨42930, by decide⟩]
def part1 : List (Fin 77381) := [⟨42931, by decide⟩,⟨42932, by decide⟩,⟨42933, by decide⟩,⟨42934, by decide⟩,⟨42935, by decide⟩,⟨42936, by decide⟩,⟨42937, by decide⟩,⟨42938, by decide⟩,⟨42939, by decide⟩,⟨42940, by decide⟩,⟨42941, by decide⟩,⟨42942, by decide⟩,⟨42943, by decide⟩,⟨42944, by decide⟩,⟨42945, by decide⟩,⟨42946, by decide⟩]
def part2 : List (Fin 77381) := [⟨42947, by decide⟩,⟨42948, by decide⟩,⟨42949, by decide⟩,⟨42950, by decide⟩,⟨42951, by decide⟩,⟨42952, by decide⟩,⟨42953, by decide⟩,⟨42954, by decide⟩,⟨42955, by decide⟩,⟨42956, by decide⟩,⟨42957, by decide⟩,⟨42958, by decide⟩,⟨42959, by decide⟩,⟨42960, by decide⟩,⟨42961, by decide⟩,⟨42962, by decide⟩]
def part3 : List (Fin 77381) := [⟨42963, by decide⟩,⟨42964, by decide⟩,⟨42965, by decide⟩,⟨42966, by decide⟩,⟨42967, by decide⟩,⟨42968, by decide⟩,⟨42969, by decide⟩,⟨42970, by decide⟩,⟨42971, by decide⟩,⟨42972, by decide⟩,⟨42973, by decide⟩,⟨42974, by decide⟩,⟨42975, by decide⟩,⟨42976, by decide⟩,⟨42977, by decide⟩,⟨42978, by decide⟩]
def part4 : List (Fin 77381) := [⟨42979, by decide⟩,⟨42980, by decide⟩,⟨42981, by decide⟩,⟨42982, by decide⟩,⟨42983, by decide⟩,⟨42984, by decide⟩,⟨42985, by decide⟩,⟨42986, by decide⟩,⟨42987, by decide⟩,⟨42988, by decide⟩,⟨42989, by decide⟩,⟨42990, by decide⟩,⟨42991, by decide⟩,⟨42992, by decide⟩,⟨42993, by decide⟩,⟨42994, by decide⟩]
def part5 : List (Fin 77381) := [⟨42995, by decide⟩,⟨42996, by decide⟩,⟨42997, by decide⟩,⟨42998, by decide⟩,⟨42999, by decide⟩,⟨43000, by decide⟩,⟨43001, by decide⟩,⟨43002, by decide⟩,⟨43003, by decide⟩,⟨43004, by decide⟩,⟨43005, by decide⟩,⟨43006, by decide⟩,⟨43007, by decide⟩,⟨43008, by decide⟩,⟨43009, by decide⟩,⟨43010, by decide⟩]
def part6 : List (Fin 77381) := [⟨43011, by decide⟩,⟨43012, by decide⟩,⟨43013, by decide⟩,⟨43014, by decide⟩,⟨43015, by decide⟩,⟨43016, by decide⟩,⟨43017, by decide⟩,⟨43018, by decide⟩,⟨43019, by decide⟩,⟨43020, by decide⟩,⟨43021, by decide⟩,⟨43022, by decide⟩,⟨43023, by decide⟩,⟨43024, by decide⟩,⟨43025, by decide⟩,⟨43026, by decide⟩]
def part7 : List (Fin 77381) := [⟨43027, by decide⟩,⟨43028, by decide⟩,⟨43029, by decide⟩,⟨43030, by decide⟩,⟨43031, by decide⟩,⟨43032, by decide⟩,⟨43033, by decide⟩,⟨43034, by decide⟩,⟨43035, by decide⟩,⟨43036, by decide⟩,⟨43037, by decide⟩,⟨43038, by decide⟩,⟨43039, by decide⟩,⟨43040, by decide⟩,⟨43041, by decide⟩,⟨43042, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42915 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42915 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42915
