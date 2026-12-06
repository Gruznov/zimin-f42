import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71899`: IDs 71899 … 72026

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71899 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71899
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71899, by decide⟩,⟨71900, by decide⟩,⟨71901, by decide⟩,⟨71902, by decide⟩,⟨71903, by decide⟩,⟨71904, by decide⟩,⟨71905, by decide⟩,⟨71906, by decide⟩,⟨71907, by decide⟩,⟨71908, by decide⟩,⟨71909, by decide⟩,⟨71910, by decide⟩,⟨71911, by decide⟩,⟨71912, by decide⟩,⟨71913, by decide⟩,⟨71914, by decide⟩]
def part1 : List (Fin 77381) := [⟨71915, by decide⟩,⟨71916, by decide⟩,⟨71917, by decide⟩,⟨71918, by decide⟩,⟨71919, by decide⟩,⟨71920, by decide⟩,⟨71921, by decide⟩,⟨71922, by decide⟩,⟨71923, by decide⟩,⟨71924, by decide⟩,⟨71925, by decide⟩,⟨71926, by decide⟩,⟨71927, by decide⟩,⟨71928, by decide⟩,⟨71929, by decide⟩,⟨71930, by decide⟩]
def part2 : List (Fin 77381) := [⟨71931, by decide⟩,⟨71932, by decide⟩,⟨71933, by decide⟩,⟨71934, by decide⟩,⟨71935, by decide⟩,⟨71936, by decide⟩,⟨71937, by decide⟩,⟨71938, by decide⟩,⟨71939, by decide⟩,⟨71940, by decide⟩,⟨71941, by decide⟩,⟨71942, by decide⟩,⟨71943, by decide⟩,⟨71944, by decide⟩,⟨71945, by decide⟩,⟨71946, by decide⟩]
def part3 : List (Fin 77381) := [⟨71947, by decide⟩,⟨71948, by decide⟩,⟨71949, by decide⟩,⟨71950, by decide⟩,⟨71951, by decide⟩,⟨71952, by decide⟩,⟨71953, by decide⟩,⟨71954, by decide⟩,⟨71955, by decide⟩,⟨71956, by decide⟩,⟨71957, by decide⟩,⟨71958, by decide⟩,⟨71959, by decide⟩,⟨71960, by decide⟩,⟨71961, by decide⟩,⟨71962, by decide⟩]
def part4 : List (Fin 77381) := [⟨71963, by decide⟩,⟨71964, by decide⟩,⟨71965, by decide⟩,⟨71966, by decide⟩,⟨71967, by decide⟩,⟨71968, by decide⟩,⟨71969, by decide⟩,⟨71970, by decide⟩,⟨71971, by decide⟩,⟨71972, by decide⟩,⟨71973, by decide⟩,⟨71974, by decide⟩,⟨71975, by decide⟩,⟨71976, by decide⟩,⟨71977, by decide⟩,⟨71978, by decide⟩]
def part5 : List (Fin 77381) := [⟨71979, by decide⟩,⟨71980, by decide⟩,⟨71981, by decide⟩,⟨71982, by decide⟩,⟨71983, by decide⟩,⟨71984, by decide⟩,⟨71985, by decide⟩,⟨71986, by decide⟩,⟨71987, by decide⟩,⟨71988, by decide⟩,⟨71989, by decide⟩,⟨71990, by decide⟩,⟨71991, by decide⟩,⟨71992, by decide⟩,⟨71993, by decide⟩,⟨71994, by decide⟩]
def part6 : List (Fin 77381) := [⟨71995, by decide⟩,⟨71996, by decide⟩,⟨71997, by decide⟩,⟨71998, by decide⟩,⟨71999, by decide⟩,⟨72000, by decide⟩,⟨72001, by decide⟩,⟨72002, by decide⟩,⟨72003, by decide⟩,⟨72004, by decide⟩,⟨72005, by decide⟩,⟨72006, by decide⟩,⟨72007, by decide⟩,⟨72008, by decide⟩,⟨72009, by decide⟩,⟨72010, by decide⟩]
def part7 : List (Fin 77381) := [⟨72011, by decide⟩,⟨72012, by decide⟩,⟨72013, by decide⟩,⟨72014, by decide⟩,⟨72015, by decide⟩,⟨72016, by decide⟩,⟨72017, by decide⟩,⟨72018, by decide⟩,⟨72019, by decide⟩,⟨72020, by decide⟩,⟨72021, by decide⟩,⟨72022, by decide⟩,⟨72023, by decide⟩,⟨72024, by decide⟩,⟨72025, by decide⟩,⟨72026, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71899 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71899 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71899
