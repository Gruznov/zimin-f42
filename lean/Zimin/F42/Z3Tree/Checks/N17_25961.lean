import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25961`: IDs 25961 … 26088

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25961 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25961
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25961, by decide⟩,⟨25962, by decide⟩,⟨25963, by decide⟩,⟨25964, by decide⟩,⟨25965, by decide⟩,⟨25966, by decide⟩,⟨25967, by decide⟩,⟨25968, by decide⟩,⟨25969, by decide⟩,⟨25970, by decide⟩,⟨25971, by decide⟩,⟨25972, by decide⟩,⟨25973, by decide⟩,⟨25974, by decide⟩,⟨25975, by decide⟩,⟨25976, by decide⟩]
def part1 : List (Fin 77381) := [⟨25977, by decide⟩,⟨25978, by decide⟩,⟨25979, by decide⟩,⟨25980, by decide⟩,⟨25981, by decide⟩,⟨25982, by decide⟩,⟨25983, by decide⟩,⟨25984, by decide⟩,⟨25985, by decide⟩,⟨25986, by decide⟩,⟨25987, by decide⟩,⟨25988, by decide⟩,⟨25989, by decide⟩,⟨25990, by decide⟩,⟨25991, by decide⟩,⟨25992, by decide⟩]
def part2 : List (Fin 77381) := [⟨25993, by decide⟩,⟨25994, by decide⟩,⟨25995, by decide⟩,⟨25996, by decide⟩,⟨25997, by decide⟩,⟨25998, by decide⟩,⟨25999, by decide⟩,⟨26000, by decide⟩,⟨26001, by decide⟩,⟨26002, by decide⟩,⟨26003, by decide⟩,⟨26004, by decide⟩,⟨26005, by decide⟩,⟨26006, by decide⟩,⟨26007, by decide⟩,⟨26008, by decide⟩]
def part3 : List (Fin 77381) := [⟨26009, by decide⟩,⟨26010, by decide⟩,⟨26011, by decide⟩,⟨26012, by decide⟩,⟨26013, by decide⟩,⟨26014, by decide⟩,⟨26015, by decide⟩,⟨26016, by decide⟩,⟨26017, by decide⟩,⟨26018, by decide⟩,⟨26019, by decide⟩,⟨26020, by decide⟩,⟨26021, by decide⟩,⟨26022, by decide⟩,⟨26023, by decide⟩,⟨26024, by decide⟩]
def part4 : List (Fin 77381) := [⟨26025, by decide⟩,⟨26026, by decide⟩,⟨26027, by decide⟩,⟨26028, by decide⟩,⟨26029, by decide⟩,⟨26030, by decide⟩,⟨26031, by decide⟩,⟨26032, by decide⟩,⟨26033, by decide⟩,⟨26034, by decide⟩,⟨26035, by decide⟩,⟨26036, by decide⟩,⟨26037, by decide⟩,⟨26038, by decide⟩,⟨26039, by decide⟩,⟨26040, by decide⟩]
def part5 : List (Fin 77381) := [⟨26041, by decide⟩,⟨26042, by decide⟩,⟨26043, by decide⟩,⟨26044, by decide⟩,⟨26045, by decide⟩,⟨26046, by decide⟩,⟨26047, by decide⟩,⟨26048, by decide⟩,⟨26049, by decide⟩,⟨26050, by decide⟩,⟨26051, by decide⟩,⟨26052, by decide⟩,⟨26053, by decide⟩,⟨26054, by decide⟩,⟨26055, by decide⟩,⟨26056, by decide⟩]
def part6 : List (Fin 77381) := [⟨26057, by decide⟩,⟨26058, by decide⟩,⟨26059, by decide⟩,⟨26060, by decide⟩,⟨26061, by decide⟩,⟨26062, by decide⟩,⟨26063, by decide⟩,⟨26064, by decide⟩,⟨26065, by decide⟩,⟨26066, by decide⟩,⟨26067, by decide⟩,⟨26068, by decide⟩,⟨26069, by decide⟩,⟨26070, by decide⟩,⟨26071, by decide⟩,⟨26072, by decide⟩]
def part7 : List (Fin 77381) := [⟨26073, by decide⟩,⟨26074, by decide⟩,⟨26075, by decide⟩,⟨26076, by decide⟩,⟨26077, by decide⟩,⟨26078, by decide⟩,⟨26079, by decide⟩,⟨26080, by decide⟩,⟨26081, by decide⟩,⟨26082, by decide⟩,⟨26083, by decide⟩,⟨26084, by decide⟩,⟨26085, by decide⟩,⟨26086, by decide⟩,⟨26087, by decide⟩,⟨26088, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25961 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25961 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25961
