import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23017`: IDs 23017 … 23144

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23017 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23017
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23017, by decide⟩,⟨23018, by decide⟩,⟨23019, by decide⟩,⟨23020, by decide⟩,⟨23021, by decide⟩,⟨23022, by decide⟩,⟨23023, by decide⟩,⟨23024, by decide⟩,⟨23025, by decide⟩,⟨23026, by decide⟩,⟨23027, by decide⟩,⟨23028, by decide⟩,⟨23029, by decide⟩,⟨23030, by decide⟩,⟨23031, by decide⟩,⟨23032, by decide⟩]
def part1 : List (Fin 77381) := [⟨23033, by decide⟩,⟨23034, by decide⟩,⟨23035, by decide⟩,⟨23036, by decide⟩,⟨23037, by decide⟩,⟨23038, by decide⟩,⟨23039, by decide⟩,⟨23040, by decide⟩,⟨23041, by decide⟩,⟨23042, by decide⟩,⟨23043, by decide⟩,⟨23044, by decide⟩,⟨23045, by decide⟩,⟨23046, by decide⟩,⟨23047, by decide⟩,⟨23048, by decide⟩]
def part2 : List (Fin 77381) := [⟨23049, by decide⟩,⟨23050, by decide⟩,⟨23051, by decide⟩,⟨23052, by decide⟩,⟨23053, by decide⟩,⟨23054, by decide⟩,⟨23055, by decide⟩,⟨23056, by decide⟩,⟨23057, by decide⟩,⟨23058, by decide⟩,⟨23059, by decide⟩,⟨23060, by decide⟩,⟨23061, by decide⟩,⟨23062, by decide⟩,⟨23063, by decide⟩,⟨23064, by decide⟩]
def part3 : List (Fin 77381) := [⟨23065, by decide⟩,⟨23066, by decide⟩,⟨23067, by decide⟩,⟨23068, by decide⟩,⟨23069, by decide⟩,⟨23070, by decide⟩,⟨23071, by decide⟩,⟨23072, by decide⟩,⟨23073, by decide⟩,⟨23074, by decide⟩,⟨23075, by decide⟩,⟨23076, by decide⟩,⟨23077, by decide⟩,⟨23078, by decide⟩,⟨23079, by decide⟩,⟨23080, by decide⟩]
def part4 : List (Fin 77381) := [⟨23081, by decide⟩,⟨23082, by decide⟩,⟨23083, by decide⟩,⟨23084, by decide⟩,⟨23085, by decide⟩,⟨23086, by decide⟩,⟨23087, by decide⟩,⟨23088, by decide⟩,⟨23089, by decide⟩,⟨23090, by decide⟩,⟨23091, by decide⟩,⟨23092, by decide⟩,⟨23093, by decide⟩,⟨23094, by decide⟩,⟨23095, by decide⟩,⟨23096, by decide⟩]
def part5 : List (Fin 77381) := [⟨23097, by decide⟩,⟨23098, by decide⟩,⟨23099, by decide⟩,⟨23100, by decide⟩,⟨23101, by decide⟩,⟨23102, by decide⟩,⟨23103, by decide⟩,⟨23104, by decide⟩,⟨23105, by decide⟩,⟨23106, by decide⟩,⟨23107, by decide⟩,⟨23108, by decide⟩,⟨23109, by decide⟩,⟨23110, by decide⟩,⟨23111, by decide⟩,⟨23112, by decide⟩]
def part6 : List (Fin 77381) := [⟨23113, by decide⟩,⟨23114, by decide⟩,⟨23115, by decide⟩,⟨23116, by decide⟩,⟨23117, by decide⟩,⟨23118, by decide⟩,⟨23119, by decide⟩,⟨23120, by decide⟩,⟨23121, by decide⟩,⟨23122, by decide⟩,⟨23123, by decide⟩,⟨23124, by decide⟩,⟨23125, by decide⟩,⟨23126, by decide⟩,⟨23127, by decide⟩,⟨23128, by decide⟩]
def part7 : List (Fin 77381) := [⟨23129, by decide⟩,⟨23130, by decide⟩,⟨23131, by decide⟩,⟨23132, by decide⟩,⟨23133, by decide⟩,⟨23134, by decide⟩,⟨23135, by decide⟩,⟨23136, by decide⟩,⟨23137, by decide⟩,⟨23138, by decide⟩,⟨23139, by decide⟩,⟨23140, by decide⟩,⟨23141, by decide⟩,⟨23142, by decide⟩,⟨23143, by decide⟩,⟨23144, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23017 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23017 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23017
