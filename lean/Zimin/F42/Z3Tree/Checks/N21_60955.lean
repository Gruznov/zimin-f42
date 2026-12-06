import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_60955`: IDs 60955 … 61082

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 60955 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_60955
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨60955, by decide⟩,⟨60956, by decide⟩,⟨60957, by decide⟩,⟨60958, by decide⟩,⟨60959, by decide⟩,⟨60960, by decide⟩,⟨60961, by decide⟩,⟨60962, by decide⟩,⟨60963, by decide⟩,⟨60964, by decide⟩,⟨60965, by decide⟩,⟨60966, by decide⟩,⟨60967, by decide⟩,⟨60968, by decide⟩,⟨60969, by decide⟩,⟨60970, by decide⟩]
def part1 : List (Fin 77381) := [⟨60971, by decide⟩,⟨60972, by decide⟩,⟨60973, by decide⟩,⟨60974, by decide⟩,⟨60975, by decide⟩,⟨60976, by decide⟩,⟨60977, by decide⟩,⟨60978, by decide⟩,⟨60979, by decide⟩,⟨60980, by decide⟩,⟨60981, by decide⟩,⟨60982, by decide⟩,⟨60983, by decide⟩,⟨60984, by decide⟩,⟨60985, by decide⟩,⟨60986, by decide⟩]
def part2 : List (Fin 77381) := [⟨60987, by decide⟩,⟨60988, by decide⟩,⟨60989, by decide⟩,⟨60990, by decide⟩,⟨60991, by decide⟩,⟨60992, by decide⟩,⟨60993, by decide⟩,⟨60994, by decide⟩,⟨60995, by decide⟩,⟨60996, by decide⟩,⟨60997, by decide⟩,⟨60998, by decide⟩,⟨60999, by decide⟩,⟨61000, by decide⟩,⟨61001, by decide⟩,⟨61002, by decide⟩]
def part3 : List (Fin 77381) := [⟨61003, by decide⟩,⟨61004, by decide⟩,⟨61005, by decide⟩,⟨61006, by decide⟩,⟨61007, by decide⟩,⟨61008, by decide⟩,⟨61009, by decide⟩,⟨61010, by decide⟩,⟨61011, by decide⟩,⟨61012, by decide⟩,⟨61013, by decide⟩,⟨61014, by decide⟩,⟨61015, by decide⟩,⟨61016, by decide⟩,⟨61017, by decide⟩,⟨61018, by decide⟩]
def part4 : List (Fin 77381) := [⟨61019, by decide⟩,⟨61020, by decide⟩,⟨61021, by decide⟩,⟨61022, by decide⟩,⟨61023, by decide⟩,⟨61024, by decide⟩,⟨61025, by decide⟩,⟨61026, by decide⟩,⟨61027, by decide⟩,⟨61028, by decide⟩,⟨61029, by decide⟩,⟨61030, by decide⟩,⟨61031, by decide⟩,⟨61032, by decide⟩,⟨61033, by decide⟩,⟨61034, by decide⟩]
def part5 : List (Fin 77381) := [⟨61035, by decide⟩,⟨61036, by decide⟩,⟨61037, by decide⟩,⟨61038, by decide⟩,⟨61039, by decide⟩,⟨61040, by decide⟩,⟨61041, by decide⟩,⟨61042, by decide⟩,⟨61043, by decide⟩,⟨61044, by decide⟩,⟨61045, by decide⟩,⟨61046, by decide⟩,⟨61047, by decide⟩,⟨61048, by decide⟩,⟨61049, by decide⟩,⟨61050, by decide⟩]
def part6 : List (Fin 77381) := [⟨61051, by decide⟩,⟨61052, by decide⟩,⟨61053, by decide⟩,⟨61054, by decide⟩,⟨61055, by decide⟩,⟨61056, by decide⟩,⟨61057, by decide⟩,⟨61058, by decide⟩,⟨61059, by decide⟩,⟨61060, by decide⟩,⟨61061, by decide⟩,⟨61062, by decide⟩,⟨61063, by decide⟩,⟨61064, by decide⟩,⟨61065, by decide⟩,⟨61066, by decide⟩]
def part7 : List (Fin 77381) := [⟨61067, by decide⟩,⟨61068, by decide⟩,⟨61069, by decide⟩,⟨61070, by decide⟩,⟨61071, by decide⟩,⟨61072, by decide⟩,⟨61073, by decide⟩,⟨61074, by decide⟩,⟨61075, by decide⟩,⟨61076, by decide⟩,⟨61077, by decide⟩,⟨61078, by decide⟩,⟨61079, by decide⟩,⟨61080, by decide⟩,⟨61081, by decide⟩,⟨61082, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 60955 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 60955 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_60955
