import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_63939`: IDs 63939 … 64066

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 63939 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_63939
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨63939, by decide⟩,⟨63940, by decide⟩,⟨63941, by decide⟩,⟨63942, by decide⟩,⟨63943, by decide⟩,⟨63944, by decide⟩,⟨63945, by decide⟩,⟨63946, by decide⟩,⟨63947, by decide⟩,⟨63948, by decide⟩,⟨63949, by decide⟩,⟨63950, by decide⟩,⟨63951, by decide⟩,⟨63952, by decide⟩,⟨63953, by decide⟩,⟨63954, by decide⟩]
def part1 : List (Fin 77381) := [⟨63955, by decide⟩,⟨63956, by decide⟩,⟨63957, by decide⟩,⟨63958, by decide⟩,⟨63959, by decide⟩,⟨63960, by decide⟩,⟨63961, by decide⟩,⟨63962, by decide⟩,⟨63963, by decide⟩,⟨63964, by decide⟩,⟨63965, by decide⟩,⟨63966, by decide⟩,⟨63967, by decide⟩,⟨63968, by decide⟩,⟨63969, by decide⟩,⟨63970, by decide⟩]
def part2 : List (Fin 77381) := [⟨63971, by decide⟩,⟨63972, by decide⟩,⟨63973, by decide⟩,⟨63974, by decide⟩,⟨63975, by decide⟩,⟨63976, by decide⟩,⟨63977, by decide⟩,⟨63978, by decide⟩,⟨63979, by decide⟩,⟨63980, by decide⟩,⟨63981, by decide⟩,⟨63982, by decide⟩,⟨63983, by decide⟩,⟨63984, by decide⟩,⟨63985, by decide⟩,⟨63986, by decide⟩]
def part3 : List (Fin 77381) := [⟨63987, by decide⟩,⟨63988, by decide⟩,⟨63989, by decide⟩,⟨63990, by decide⟩,⟨63991, by decide⟩,⟨63992, by decide⟩,⟨63993, by decide⟩,⟨63994, by decide⟩,⟨63995, by decide⟩,⟨63996, by decide⟩,⟨63997, by decide⟩,⟨63998, by decide⟩,⟨63999, by decide⟩,⟨64000, by decide⟩,⟨64001, by decide⟩,⟨64002, by decide⟩]
def part4 : List (Fin 77381) := [⟨64003, by decide⟩,⟨64004, by decide⟩,⟨64005, by decide⟩,⟨64006, by decide⟩,⟨64007, by decide⟩,⟨64008, by decide⟩,⟨64009, by decide⟩,⟨64010, by decide⟩,⟨64011, by decide⟩,⟨64012, by decide⟩,⟨64013, by decide⟩,⟨64014, by decide⟩,⟨64015, by decide⟩,⟨64016, by decide⟩,⟨64017, by decide⟩,⟨64018, by decide⟩]
def part5 : List (Fin 77381) := [⟨64019, by decide⟩,⟨64020, by decide⟩,⟨64021, by decide⟩,⟨64022, by decide⟩,⟨64023, by decide⟩,⟨64024, by decide⟩,⟨64025, by decide⟩,⟨64026, by decide⟩,⟨64027, by decide⟩,⟨64028, by decide⟩,⟨64029, by decide⟩,⟨64030, by decide⟩,⟨64031, by decide⟩,⟨64032, by decide⟩,⟨64033, by decide⟩,⟨64034, by decide⟩]
def part6 : List (Fin 77381) := [⟨64035, by decide⟩,⟨64036, by decide⟩,⟨64037, by decide⟩,⟨64038, by decide⟩,⟨64039, by decide⟩,⟨64040, by decide⟩,⟨64041, by decide⟩,⟨64042, by decide⟩,⟨64043, by decide⟩,⟨64044, by decide⟩,⟨64045, by decide⟩,⟨64046, by decide⟩,⟨64047, by decide⟩,⟨64048, by decide⟩,⟨64049, by decide⟩,⟨64050, by decide⟩]
def part7 : List (Fin 77381) := [⟨64051, by decide⟩,⟨64052, by decide⟩,⟨64053, by decide⟩,⟨64054, by decide⟩,⟨64055, by decide⟩,⟨64056, by decide⟩,⟨64057, by decide⟩,⟨64058, by decide⟩,⟨64059, by decide⟩,⟨64060, by decide⟩,⟨64061, by decide⟩,⟨64062, by decide⟩,⟨64063, by decide⟩,⟨64064, by decide⟩,⟨64065, by decide⟩,⟨64066, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 63939 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 63939 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_63939
