import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_47955`: IDs 47955 … 48082

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 47955 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_47955
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨47955, by decide⟩,⟨47956, by decide⟩,⟨47957, by decide⟩,⟨47958, by decide⟩,⟨47959, by decide⟩,⟨47960, by decide⟩,⟨47961, by decide⟩,⟨47962, by decide⟩,⟨47963, by decide⟩,⟨47964, by decide⟩,⟨47965, by decide⟩,⟨47966, by decide⟩,⟨47967, by decide⟩,⟨47968, by decide⟩,⟨47969, by decide⟩,⟨47970, by decide⟩]
def part1 : List (Fin 77381) := [⟨47971, by decide⟩,⟨47972, by decide⟩,⟨47973, by decide⟩,⟨47974, by decide⟩,⟨47975, by decide⟩,⟨47976, by decide⟩,⟨47977, by decide⟩,⟨47978, by decide⟩,⟨47979, by decide⟩,⟨47980, by decide⟩,⟨47981, by decide⟩,⟨47982, by decide⟩,⟨47983, by decide⟩,⟨47984, by decide⟩,⟨47985, by decide⟩,⟨47986, by decide⟩]
def part2 : List (Fin 77381) := [⟨47987, by decide⟩,⟨47988, by decide⟩,⟨47989, by decide⟩,⟨47990, by decide⟩,⟨47991, by decide⟩,⟨47992, by decide⟩,⟨47993, by decide⟩,⟨47994, by decide⟩,⟨47995, by decide⟩,⟨47996, by decide⟩,⟨47997, by decide⟩,⟨47998, by decide⟩,⟨47999, by decide⟩,⟨48000, by decide⟩,⟨48001, by decide⟩,⟨48002, by decide⟩]
def part3 : List (Fin 77381) := [⟨48003, by decide⟩,⟨48004, by decide⟩,⟨48005, by decide⟩,⟨48006, by decide⟩,⟨48007, by decide⟩,⟨48008, by decide⟩,⟨48009, by decide⟩,⟨48010, by decide⟩,⟨48011, by decide⟩,⟨48012, by decide⟩,⟨48013, by decide⟩,⟨48014, by decide⟩,⟨48015, by decide⟩,⟨48016, by decide⟩,⟨48017, by decide⟩,⟨48018, by decide⟩]
def part4 : List (Fin 77381) := [⟨48019, by decide⟩,⟨48020, by decide⟩,⟨48021, by decide⟩,⟨48022, by decide⟩,⟨48023, by decide⟩,⟨48024, by decide⟩,⟨48025, by decide⟩,⟨48026, by decide⟩,⟨48027, by decide⟩,⟨48028, by decide⟩,⟨48029, by decide⟩,⟨48030, by decide⟩,⟨48031, by decide⟩,⟨48032, by decide⟩,⟨48033, by decide⟩,⟨48034, by decide⟩]
def part5 : List (Fin 77381) := [⟨48035, by decide⟩,⟨48036, by decide⟩,⟨48037, by decide⟩,⟨48038, by decide⟩,⟨48039, by decide⟩,⟨48040, by decide⟩,⟨48041, by decide⟩,⟨48042, by decide⟩,⟨48043, by decide⟩,⟨48044, by decide⟩,⟨48045, by decide⟩,⟨48046, by decide⟩,⟨48047, by decide⟩,⟨48048, by decide⟩,⟨48049, by decide⟩,⟨48050, by decide⟩]
def part6 : List (Fin 77381) := [⟨48051, by decide⟩,⟨48052, by decide⟩,⟨48053, by decide⟩,⟨48054, by decide⟩,⟨48055, by decide⟩,⟨48056, by decide⟩,⟨48057, by decide⟩,⟨48058, by decide⟩,⟨48059, by decide⟩,⟨48060, by decide⟩,⟨48061, by decide⟩,⟨48062, by decide⟩,⟨48063, by decide⟩,⟨48064, by decide⟩,⟨48065, by decide⟩,⟨48066, by decide⟩]
def part7 : List (Fin 77381) := [⟨48067, by decide⟩,⟨48068, by decide⟩,⟨48069, by decide⟩,⟨48070, by decide⟩,⟨48071, by decide⟩,⟨48072, by decide⟩,⟨48073, by decide⟩,⟨48074, by decide⟩,⟨48075, by decide⟩,⟨48076, by decide⟩,⟨48077, by decide⟩,⟨48078, by decide⟩,⟨48079, by decide⟩,⟨48080, by decide⟩,⟨48081, by decide⟩,⟨48082, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 47955 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 47955 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_47955
