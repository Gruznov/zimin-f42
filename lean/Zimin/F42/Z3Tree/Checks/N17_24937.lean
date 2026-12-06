import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_24937`: IDs 24937 … 25064

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 24937 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_24937
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨24937, by decide⟩,⟨24938, by decide⟩,⟨24939, by decide⟩,⟨24940, by decide⟩,⟨24941, by decide⟩,⟨24942, by decide⟩,⟨24943, by decide⟩,⟨24944, by decide⟩,⟨24945, by decide⟩,⟨24946, by decide⟩,⟨24947, by decide⟩,⟨24948, by decide⟩,⟨24949, by decide⟩,⟨24950, by decide⟩,⟨24951, by decide⟩,⟨24952, by decide⟩]
def part1 : List (Fin 77381) := [⟨24953, by decide⟩,⟨24954, by decide⟩,⟨24955, by decide⟩,⟨24956, by decide⟩,⟨24957, by decide⟩,⟨24958, by decide⟩,⟨24959, by decide⟩,⟨24960, by decide⟩,⟨24961, by decide⟩,⟨24962, by decide⟩,⟨24963, by decide⟩,⟨24964, by decide⟩,⟨24965, by decide⟩,⟨24966, by decide⟩,⟨24967, by decide⟩,⟨24968, by decide⟩]
def part2 : List (Fin 77381) := [⟨24969, by decide⟩,⟨24970, by decide⟩,⟨24971, by decide⟩,⟨24972, by decide⟩,⟨24973, by decide⟩,⟨24974, by decide⟩,⟨24975, by decide⟩,⟨24976, by decide⟩,⟨24977, by decide⟩,⟨24978, by decide⟩,⟨24979, by decide⟩,⟨24980, by decide⟩,⟨24981, by decide⟩,⟨24982, by decide⟩,⟨24983, by decide⟩,⟨24984, by decide⟩]
def part3 : List (Fin 77381) := [⟨24985, by decide⟩,⟨24986, by decide⟩,⟨24987, by decide⟩,⟨24988, by decide⟩,⟨24989, by decide⟩,⟨24990, by decide⟩,⟨24991, by decide⟩,⟨24992, by decide⟩,⟨24993, by decide⟩,⟨24994, by decide⟩,⟨24995, by decide⟩,⟨24996, by decide⟩,⟨24997, by decide⟩,⟨24998, by decide⟩,⟨24999, by decide⟩,⟨25000, by decide⟩]
def part4 : List (Fin 77381) := [⟨25001, by decide⟩,⟨25002, by decide⟩,⟨25003, by decide⟩,⟨25004, by decide⟩,⟨25005, by decide⟩,⟨25006, by decide⟩,⟨25007, by decide⟩,⟨25008, by decide⟩,⟨25009, by decide⟩,⟨25010, by decide⟩,⟨25011, by decide⟩,⟨25012, by decide⟩,⟨25013, by decide⟩,⟨25014, by decide⟩,⟨25015, by decide⟩,⟨25016, by decide⟩]
def part5 : List (Fin 77381) := [⟨25017, by decide⟩,⟨25018, by decide⟩,⟨25019, by decide⟩,⟨25020, by decide⟩,⟨25021, by decide⟩,⟨25022, by decide⟩,⟨25023, by decide⟩,⟨25024, by decide⟩,⟨25025, by decide⟩,⟨25026, by decide⟩,⟨25027, by decide⟩,⟨25028, by decide⟩,⟨25029, by decide⟩,⟨25030, by decide⟩,⟨25031, by decide⟩,⟨25032, by decide⟩]
def part6 : List (Fin 77381) := [⟨25033, by decide⟩,⟨25034, by decide⟩,⟨25035, by decide⟩,⟨25036, by decide⟩,⟨25037, by decide⟩,⟨25038, by decide⟩,⟨25039, by decide⟩,⟨25040, by decide⟩,⟨25041, by decide⟩,⟨25042, by decide⟩,⟨25043, by decide⟩,⟨25044, by decide⟩,⟨25045, by decide⟩,⟨25046, by decide⟩,⟨25047, by decide⟩,⟨25048, by decide⟩]
def part7 : List (Fin 77381) := [⟨25049, by decide⟩,⟨25050, by decide⟩,⟨25051, by decide⟩,⟨25052, by decide⟩,⟨25053, by decide⟩,⟨25054, by decide⟩,⟨25055, by decide⟩,⟨25056, by decide⟩,⟨25057, by decide⟩,⟨25058, by decide⟩,⟨25059, by decide⟩,⟨25060, by decide⟩,⟨25061, by decide⟩,⟨25062, by decide⟩,⟨25063, by decide⟩,⟨25064, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 24937 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 24937 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_24937
