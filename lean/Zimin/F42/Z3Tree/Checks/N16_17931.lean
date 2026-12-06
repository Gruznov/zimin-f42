import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17931`: IDs 17931 … 18058

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17931 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17931
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17931, by decide⟩,⟨17932, by decide⟩,⟨17933, by decide⟩,⟨17934, by decide⟩,⟨17935, by decide⟩,⟨17936, by decide⟩,⟨17937, by decide⟩,⟨17938, by decide⟩,⟨17939, by decide⟩,⟨17940, by decide⟩,⟨17941, by decide⟩,⟨17942, by decide⟩,⟨17943, by decide⟩,⟨17944, by decide⟩,⟨17945, by decide⟩,⟨17946, by decide⟩]
def part1 : List (Fin 77381) := [⟨17947, by decide⟩,⟨17948, by decide⟩,⟨17949, by decide⟩,⟨17950, by decide⟩,⟨17951, by decide⟩,⟨17952, by decide⟩,⟨17953, by decide⟩,⟨17954, by decide⟩,⟨17955, by decide⟩,⟨17956, by decide⟩,⟨17957, by decide⟩,⟨17958, by decide⟩,⟨17959, by decide⟩,⟨17960, by decide⟩,⟨17961, by decide⟩,⟨17962, by decide⟩]
def part2 : List (Fin 77381) := [⟨17963, by decide⟩,⟨17964, by decide⟩,⟨17965, by decide⟩,⟨17966, by decide⟩,⟨17967, by decide⟩,⟨17968, by decide⟩,⟨17969, by decide⟩,⟨17970, by decide⟩,⟨17971, by decide⟩,⟨17972, by decide⟩,⟨17973, by decide⟩,⟨17974, by decide⟩,⟨17975, by decide⟩,⟨17976, by decide⟩,⟨17977, by decide⟩,⟨17978, by decide⟩]
def part3 : List (Fin 77381) := [⟨17979, by decide⟩,⟨17980, by decide⟩,⟨17981, by decide⟩,⟨17982, by decide⟩,⟨17983, by decide⟩,⟨17984, by decide⟩,⟨17985, by decide⟩,⟨17986, by decide⟩,⟨17987, by decide⟩,⟨17988, by decide⟩,⟨17989, by decide⟩,⟨17990, by decide⟩,⟨17991, by decide⟩,⟨17992, by decide⟩,⟨17993, by decide⟩,⟨17994, by decide⟩]
def part4 : List (Fin 77381) := [⟨17995, by decide⟩,⟨17996, by decide⟩,⟨17997, by decide⟩,⟨17998, by decide⟩,⟨17999, by decide⟩,⟨18000, by decide⟩,⟨18001, by decide⟩,⟨18002, by decide⟩,⟨18003, by decide⟩,⟨18004, by decide⟩,⟨18005, by decide⟩,⟨18006, by decide⟩,⟨18007, by decide⟩,⟨18008, by decide⟩,⟨18009, by decide⟩,⟨18010, by decide⟩]
def part5 : List (Fin 77381) := [⟨18011, by decide⟩,⟨18012, by decide⟩,⟨18013, by decide⟩,⟨18014, by decide⟩,⟨18015, by decide⟩,⟨18016, by decide⟩,⟨18017, by decide⟩,⟨18018, by decide⟩,⟨18019, by decide⟩,⟨18020, by decide⟩,⟨18021, by decide⟩,⟨18022, by decide⟩,⟨18023, by decide⟩,⟨18024, by decide⟩,⟨18025, by decide⟩,⟨18026, by decide⟩]
def part6 : List (Fin 77381) := [⟨18027, by decide⟩,⟨18028, by decide⟩,⟨18029, by decide⟩,⟨18030, by decide⟩,⟨18031, by decide⟩,⟨18032, by decide⟩,⟨18033, by decide⟩,⟨18034, by decide⟩,⟨18035, by decide⟩,⟨18036, by decide⟩,⟨18037, by decide⟩,⟨18038, by decide⟩,⟨18039, by decide⟩,⟨18040, by decide⟩,⟨18041, by decide⟩,⟨18042, by decide⟩]
def part7 : List (Fin 77381) := [⟨18043, by decide⟩,⟨18044, by decide⟩,⟨18045, by decide⟩,⟨18046, by decide⟩,⟨18047, by decide⟩,⟨18048, by decide⟩,⟨18049, by decide⟩,⟨18050, by decide⟩,⟨18051, by decide⟩,⟨18052, by decide⟩,⟨18053, by decide⟩,⟨18054, by decide⟩,⟨18055, by decide⟩,⟨18056, by decide⟩,⟨18057, by decide⟩,⟨18058, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17931 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17931 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17931
