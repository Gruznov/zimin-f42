import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74951`: IDs 74951 … 75036

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74951 86`, proved in 6 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74951
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74951, by decide⟩,⟨74952, by decide⟩,⟨74953, by decide⟩,⟨74954, by decide⟩,⟨74955, by decide⟩,⟨74956, by decide⟩,⟨74957, by decide⟩,⟨74958, by decide⟩,⟨74959, by decide⟩,⟨74960, by decide⟩,⟨74961, by decide⟩,⟨74962, by decide⟩,⟨74963, by decide⟩,⟨74964, by decide⟩,⟨74965, by decide⟩,⟨74966, by decide⟩]
def part1 : List (Fin 77381) := [⟨74967, by decide⟩,⟨74968, by decide⟩,⟨74969, by decide⟩,⟨74970, by decide⟩,⟨74971, by decide⟩,⟨74972, by decide⟩,⟨74973, by decide⟩,⟨74974, by decide⟩,⟨74975, by decide⟩,⟨74976, by decide⟩,⟨74977, by decide⟩,⟨74978, by decide⟩,⟨74979, by decide⟩,⟨74980, by decide⟩,⟨74981, by decide⟩,⟨74982, by decide⟩]
def part2 : List (Fin 77381) := [⟨74983, by decide⟩,⟨74984, by decide⟩,⟨74985, by decide⟩,⟨74986, by decide⟩,⟨74987, by decide⟩,⟨74988, by decide⟩,⟨74989, by decide⟩,⟨74990, by decide⟩,⟨74991, by decide⟩,⟨74992, by decide⟩,⟨74993, by decide⟩,⟨74994, by decide⟩,⟨74995, by decide⟩,⟨74996, by decide⟩,⟨74997, by decide⟩,⟨74998, by decide⟩]
def part3 : List (Fin 77381) := [⟨74999, by decide⟩,⟨75000, by decide⟩,⟨75001, by decide⟩,⟨75002, by decide⟩,⟨75003, by decide⟩,⟨75004, by decide⟩,⟨75005, by decide⟩,⟨75006, by decide⟩,⟨75007, by decide⟩,⟨75008, by decide⟩,⟨75009, by decide⟩,⟨75010, by decide⟩,⟨75011, by decide⟩,⟨75012, by decide⟩,⟨75013, by decide⟩,⟨75014, by decide⟩]
def part4 : List (Fin 77381) := [⟨75015, by decide⟩,⟨75016, by decide⟩,⟨75017, by decide⟩,⟨75018, by decide⟩,⟨75019, by decide⟩,⟨75020, by decide⟩,⟨75021, by decide⟩,⟨75022, by decide⟩,⟨75023, by decide⟩,⟨75024, by decide⟩,⟨75025, by decide⟩,⟨75026, by decide⟩,⟨75027, by decide⟩,⟨75028, by decide⟩,⟨75029, by decide⟩,⟨75030, by decide⟩]
def part5 : List (Fin 77381) := [⟨75031, by decide⟩,⟨75032, by decide⟩,⟨75033, by decide⟩,⟨75034, by decide⟩,⟨75035, by decide⟩,⟨75036, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([]))))))
theorem parts_exact : allParts = blockIds 74951 86 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74951 86) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([]))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([])))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ ([]))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ ([])))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ ([]))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 ([])).mpr ⟨part5_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74951
