import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_54939`: IDs 54939 … 55066

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54939 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_54939
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54939, by decide⟩,⟨54940, by decide⟩,⟨54941, by decide⟩,⟨54942, by decide⟩,⟨54943, by decide⟩,⟨54944, by decide⟩,⟨54945, by decide⟩,⟨54946, by decide⟩,⟨54947, by decide⟩,⟨54948, by decide⟩,⟨54949, by decide⟩,⟨54950, by decide⟩,⟨54951, by decide⟩,⟨54952, by decide⟩,⟨54953, by decide⟩,⟨54954, by decide⟩]
def part1 : List (Fin 77381) := [⟨54955, by decide⟩,⟨54956, by decide⟩,⟨54957, by decide⟩,⟨54958, by decide⟩,⟨54959, by decide⟩,⟨54960, by decide⟩,⟨54961, by decide⟩,⟨54962, by decide⟩,⟨54963, by decide⟩,⟨54964, by decide⟩,⟨54965, by decide⟩,⟨54966, by decide⟩,⟨54967, by decide⟩,⟨54968, by decide⟩,⟨54969, by decide⟩,⟨54970, by decide⟩]
def part2 : List (Fin 77381) := [⟨54971, by decide⟩,⟨54972, by decide⟩,⟨54973, by decide⟩,⟨54974, by decide⟩,⟨54975, by decide⟩,⟨54976, by decide⟩,⟨54977, by decide⟩,⟨54978, by decide⟩,⟨54979, by decide⟩,⟨54980, by decide⟩,⟨54981, by decide⟩,⟨54982, by decide⟩,⟨54983, by decide⟩,⟨54984, by decide⟩,⟨54985, by decide⟩,⟨54986, by decide⟩]
def part3 : List (Fin 77381) := [⟨54987, by decide⟩,⟨54988, by decide⟩,⟨54989, by decide⟩,⟨54990, by decide⟩,⟨54991, by decide⟩,⟨54992, by decide⟩,⟨54993, by decide⟩,⟨54994, by decide⟩,⟨54995, by decide⟩,⟨54996, by decide⟩,⟨54997, by decide⟩,⟨54998, by decide⟩,⟨54999, by decide⟩,⟨55000, by decide⟩,⟨55001, by decide⟩,⟨55002, by decide⟩]
def part4 : List (Fin 77381) := [⟨55003, by decide⟩,⟨55004, by decide⟩,⟨55005, by decide⟩,⟨55006, by decide⟩,⟨55007, by decide⟩,⟨55008, by decide⟩,⟨55009, by decide⟩,⟨55010, by decide⟩,⟨55011, by decide⟩,⟨55012, by decide⟩,⟨55013, by decide⟩,⟨55014, by decide⟩,⟨55015, by decide⟩,⟨55016, by decide⟩,⟨55017, by decide⟩,⟨55018, by decide⟩]
def part5 : List (Fin 77381) := [⟨55019, by decide⟩,⟨55020, by decide⟩,⟨55021, by decide⟩,⟨55022, by decide⟩,⟨55023, by decide⟩,⟨55024, by decide⟩,⟨55025, by decide⟩,⟨55026, by decide⟩,⟨55027, by decide⟩,⟨55028, by decide⟩,⟨55029, by decide⟩,⟨55030, by decide⟩,⟨55031, by decide⟩,⟨55032, by decide⟩,⟨55033, by decide⟩,⟨55034, by decide⟩]
def part6 : List (Fin 77381) := [⟨55035, by decide⟩,⟨55036, by decide⟩,⟨55037, by decide⟩,⟨55038, by decide⟩,⟨55039, by decide⟩,⟨55040, by decide⟩,⟨55041, by decide⟩,⟨55042, by decide⟩,⟨55043, by decide⟩,⟨55044, by decide⟩,⟨55045, by decide⟩,⟨55046, by decide⟩,⟨55047, by decide⟩,⟨55048, by decide⟩,⟨55049, by decide⟩,⟨55050, by decide⟩]
def part7 : List (Fin 77381) := [⟨55051, by decide⟩,⟨55052, by decide⟩,⟨55053, by decide⟩,⟨55054, by decide⟩,⟨55055, by decide⟩,⟨55056, by decide⟩,⟨55057, by decide⟩,⟨55058, by decide⟩,⟨55059, by decide⟩,⟨55060, by decide⟩,⟨55061, by decide⟩,⟨55062, by decide⟩,⟨55063, by decide⟩,⟨55064, by decide⟩,⟨55065, by decide⟩,⟨55066, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54939 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54939 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_54939
