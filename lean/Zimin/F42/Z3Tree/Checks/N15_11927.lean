import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11927`: IDs 11927 … 12054

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11927 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11927
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11927, by decide⟩,⟨11928, by decide⟩,⟨11929, by decide⟩,⟨11930, by decide⟩,⟨11931, by decide⟩,⟨11932, by decide⟩,⟨11933, by decide⟩,⟨11934, by decide⟩,⟨11935, by decide⟩,⟨11936, by decide⟩,⟨11937, by decide⟩,⟨11938, by decide⟩,⟨11939, by decide⟩,⟨11940, by decide⟩,⟨11941, by decide⟩,⟨11942, by decide⟩]
def part1 : List (Fin 77381) := [⟨11943, by decide⟩,⟨11944, by decide⟩,⟨11945, by decide⟩,⟨11946, by decide⟩,⟨11947, by decide⟩,⟨11948, by decide⟩,⟨11949, by decide⟩,⟨11950, by decide⟩,⟨11951, by decide⟩,⟨11952, by decide⟩,⟨11953, by decide⟩,⟨11954, by decide⟩,⟨11955, by decide⟩,⟨11956, by decide⟩,⟨11957, by decide⟩,⟨11958, by decide⟩]
def part2 : List (Fin 77381) := [⟨11959, by decide⟩,⟨11960, by decide⟩,⟨11961, by decide⟩,⟨11962, by decide⟩,⟨11963, by decide⟩,⟨11964, by decide⟩,⟨11965, by decide⟩,⟨11966, by decide⟩,⟨11967, by decide⟩,⟨11968, by decide⟩,⟨11969, by decide⟩,⟨11970, by decide⟩,⟨11971, by decide⟩,⟨11972, by decide⟩,⟨11973, by decide⟩,⟨11974, by decide⟩]
def part3 : List (Fin 77381) := [⟨11975, by decide⟩,⟨11976, by decide⟩,⟨11977, by decide⟩,⟨11978, by decide⟩,⟨11979, by decide⟩,⟨11980, by decide⟩,⟨11981, by decide⟩,⟨11982, by decide⟩,⟨11983, by decide⟩,⟨11984, by decide⟩,⟨11985, by decide⟩,⟨11986, by decide⟩,⟨11987, by decide⟩,⟨11988, by decide⟩,⟨11989, by decide⟩,⟨11990, by decide⟩]
def part4 : List (Fin 77381) := [⟨11991, by decide⟩,⟨11992, by decide⟩,⟨11993, by decide⟩,⟨11994, by decide⟩,⟨11995, by decide⟩,⟨11996, by decide⟩,⟨11997, by decide⟩,⟨11998, by decide⟩,⟨11999, by decide⟩,⟨12000, by decide⟩,⟨12001, by decide⟩,⟨12002, by decide⟩,⟨12003, by decide⟩,⟨12004, by decide⟩,⟨12005, by decide⟩,⟨12006, by decide⟩]
def part5 : List (Fin 77381) := [⟨12007, by decide⟩,⟨12008, by decide⟩,⟨12009, by decide⟩,⟨12010, by decide⟩,⟨12011, by decide⟩,⟨12012, by decide⟩,⟨12013, by decide⟩,⟨12014, by decide⟩,⟨12015, by decide⟩,⟨12016, by decide⟩,⟨12017, by decide⟩,⟨12018, by decide⟩,⟨12019, by decide⟩,⟨12020, by decide⟩,⟨12021, by decide⟩,⟨12022, by decide⟩]
def part6 : List (Fin 77381) := [⟨12023, by decide⟩,⟨12024, by decide⟩,⟨12025, by decide⟩,⟨12026, by decide⟩,⟨12027, by decide⟩,⟨12028, by decide⟩,⟨12029, by decide⟩,⟨12030, by decide⟩,⟨12031, by decide⟩,⟨12032, by decide⟩,⟨12033, by decide⟩,⟨12034, by decide⟩,⟨12035, by decide⟩,⟨12036, by decide⟩,⟨12037, by decide⟩,⟨12038, by decide⟩]
def part7 : List (Fin 77381) := [⟨12039, by decide⟩,⟨12040, by decide⟩,⟨12041, by decide⟩,⟨12042, by decide⟩,⟨12043, by decide⟩,⟨12044, by decide⟩,⟨12045, by decide⟩,⟨12046, by decide⟩,⟨12047, by decide⟩,⟨12048, by decide⟩,⟨12049, by decide⟩,⟨12050, by decide⟩,⟨12051, by decide⟩,⟨12052, by decide⟩,⟨12053, by decide⟩,⟨12054, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11927 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11927 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11927
