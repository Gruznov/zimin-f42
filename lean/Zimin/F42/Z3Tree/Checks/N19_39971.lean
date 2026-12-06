import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39971`: IDs 39971 … 40098

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39971 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39971
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39971, by decide⟩,⟨39972, by decide⟩,⟨39973, by decide⟩,⟨39974, by decide⟩,⟨39975, by decide⟩,⟨39976, by decide⟩,⟨39977, by decide⟩,⟨39978, by decide⟩,⟨39979, by decide⟩,⟨39980, by decide⟩,⟨39981, by decide⟩,⟨39982, by decide⟩,⟨39983, by decide⟩,⟨39984, by decide⟩,⟨39985, by decide⟩,⟨39986, by decide⟩]
def part1 : List (Fin 77381) := [⟨39987, by decide⟩,⟨39988, by decide⟩,⟨39989, by decide⟩,⟨39990, by decide⟩,⟨39991, by decide⟩,⟨39992, by decide⟩,⟨39993, by decide⟩,⟨39994, by decide⟩,⟨39995, by decide⟩,⟨39996, by decide⟩,⟨39997, by decide⟩,⟨39998, by decide⟩,⟨39999, by decide⟩,⟨40000, by decide⟩,⟨40001, by decide⟩,⟨40002, by decide⟩]
def part2 : List (Fin 77381) := [⟨40003, by decide⟩,⟨40004, by decide⟩,⟨40005, by decide⟩,⟨40006, by decide⟩,⟨40007, by decide⟩,⟨40008, by decide⟩,⟨40009, by decide⟩,⟨40010, by decide⟩,⟨40011, by decide⟩,⟨40012, by decide⟩,⟨40013, by decide⟩,⟨40014, by decide⟩,⟨40015, by decide⟩,⟨40016, by decide⟩,⟨40017, by decide⟩,⟨40018, by decide⟩]
def part3 : List (Fin 77381) := [⟨40019, by decide⟩,⟨40020, by decide⟩,⟨40021, by decide⟩,⟨40022, by decide⟩,⟨40023, by decide⟩,⟨40024, by decide⟩,⟨40025, by decide⟩,⟨40026, by decide⟩,⟨40027, by decide⟩,⟨40028, by decide⟩,⟨40029, by decide⟩,⟨40030, by decide⟩,⟨40031, by decide⟩,⟨40032, by decide⟩,⟨40033, by decide⟩,⟨40034, by decide⟩]
def part4 : List (Fin 77381) := [⟨40035, by decide⟩,⟨40036, by decide⟩,⟨40037, by decide⟩,⟨40038, by decide⟩,⟨40039, by decide⟩,⟨40040, by decide⟩,⟨40041, by decide⟩,⟨40042, by decide⟩,⟨40043, by decide⟩,⟨40044, by decide⟩,⟨40045, by decide⟩,⟨40046, by decide⟩,⟨40047, by decide⟩,⟨40048, by decide⟩,⟨40049, by decide⟩,⟨40050, by decide⟩]
def part5 : List (Fin 77381) := [⟨40051, by decide⟩,⟨40052, by decide⟩,⟨40053, by decide⟩,⟨40054, by decide⟩,⟨40055, by decide⟩,⟨40056, by decide⟩,⟨40057, by decide⟩,⟨40058, by decide⟩,⟨40059, by decide⟩,⟨40060, by decide⟩,⟨40061, by decide⟩,⟨40062, by decide⟩,⟨40063, by decide⟩,⟨40064, by decide⟩,⟨40065, by decide⟩,⟨40066, by decide⟩]
def part6 : List (Fin 77381) := [⟨40067, by decide⟩,⟨40068, by decide⟩,⟨40069, by decide⟩,⟨40070, by decide⟩,⟨40071, by decide⟩,⟨40072, by decide⟩,⟨40073, by decide⟩,⟨40074, by decide⟩,⟨40075, by decide⟩,⟨40076, by decide⟩,⟨40077, by decide⟩,⟨40078, by decide⟩,⟨40079, by decide⟩,⟨40080, by decide⟩,⟨40081, by decide⟩,⟨40082, by decide⟩]
def part7 : List (Fin 77381) := [⟨40083, by decide⟩,⟨40084, by decide⟩,⟨40085, by decide⟩,⟨40086, by decide⟩,⟨40087, by decide⟩,⟨40088, by decide⟩,⟨40089, by decide⟩,⟨40090, by decide⟩,⟨40091, by decide⟩,⟨40092, by decide⟩,⟨40093, by decide⟩,⟨40094, by decide⟩,⟨40095, by decide⟩,⟨40096, by decide⟩,⟨40097, by decide⟩,⟨40098, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39971 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39971 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39971
