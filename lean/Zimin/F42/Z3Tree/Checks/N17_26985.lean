import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_26985`: IDs 26985 … 27112

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 26985 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_26985
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨26985, by decide⟩,⟨26986, by decide⟩,⟨26987, by decide⟩,⟨26988, by decide⟩,⟨26989, by decide⟩,⟨26990, by decide⟩,⟨26991, by decide⟩,⟨26992, by decide⟩,⟨26993, by decide⟩,⟨26994, by decide⟩,⟨26995, by decide⟩,⟨26996, by decide⟩,⟨26997, by decide⟩,⟨26998, by decide⟩,⟨26999, by decide⟩,⟨27000, by decide⟩]
def part1 : List (Fin 77381) := [⟨27001, by decide⟩,⟨27002, by decide⟩,⟨27003, by decide⟩,⟨27004, by decide⟩,⟨27005, by decide⟩,⟨27006, by decide⟩,⟨27007, by decide⟩,⟨27008, by decide⟩,⟨27009, by decide⟩,⟨27010, by decide⟩,⟨27011, by decide⟩,⟨27012, by decide⟩,⟨27013, by decide⟩,⟨27014, by decide⟩,⟨27015, by decide⟩,⟨27016, by decide⟩]
def part2 : List (Fin 77381) := [⟨27017, by decide⟩,⟨27018, by decide⟩,⟨27019, by decide⟩,⟨27020, by decide⟩,⟨27021, by decide⟩,⟨27022, by decide⟩,⟨27023, by decide⟩,⟨27024, by decide⟩,⟨27025, by decide⟩,⟨27026, by decide⟩,⟨27027, by decide⟩,⟨27028, by decide⟩,⟨27029, by decide⟩,⟨27030, by decide⟩,⟨27031, by decide⟩,⟨27032, by decide⟩]
def part3 : List (Fin 77381) := [⟨27033, by decide⟩,⟨27034, by decide⟩,⟨27035, by decide⟩,⟨27036, by decide⟩,⟨27037, by decide⟩,⟨27038, by decide⟩,⟨27039, by decide⟩,⟨27040, by decide⟩,⟨27041, by decide⟩,⟨27042, by decide⟩,⟨27043, by decide⟩,⟨27044, by decide⟩,⟨27045, by decide⟩,⟨27046, by decide⟩,⟨27047, by decide⟩,⟨27048, by decide⟩]
def part4 : List (Fin 77381) := [⟨27049, by decide⟩,⟨27050, by decide⟩,⟨27051, by decide⟩,⟨27052, by decide⟩,⟨27053, by decide⟩,⟨27054, by decide⟩,⟨27055, by decide⟩,⟨27056, by decide⟩,⟨27057, by decide⟩,⟨27058, by decide⟩,⟨27059, by decide⟩,⟨27060, by decide⟩,⟨27061, by decide⟩,⟨27062, by decide⟩,⟨27063, by decide⟩,⟨27064, by decide⟩]
def part5 : List (Fin 77381) := [⟨27065, by decide⟩,⟨27066, by decide⟩,⟨27067, by decide⟩,⟨27068, by decide⟩,⟨27069, by decide⟩,⟨27070, by decide⟩,⟨27071, by decide⟩,⟨27072, by decide⟩,⟨27073, by decide⟩,⟨27074, by decide⟩,⟨27075, by decide⟩,⟨27076, by decide⟩,⟨27077, by decide⟩,⟨27078, by decide⟩,⟨27079, by decide⟩,⟨27080, by decide⟩]
def part6 : List (Fin 77381) := [⟨27081, by decide⟩,⟨27082, by decide⟩,⟨27083, by decide⟩,⟨27084, by decide⟩,⟨27085, by decide⟩,⟨27086, by decide⟩,⟨27087, by decide⟩,⟨27088, by decide⟩,⟨27089, by decide⟩,⟨27090, by decide⟩,⟨27091, by decide⟩,⟨27092, by decide⟩,⟨27093, by decide⟩,⟨27094, by decide⟩,⟨27095, by decide⟩,⟨27096, by decide⟩]
def part7 : List (Fin 77381) := [⟨27097, by decide⟩,⟨27098, by decide⟩,⟨27099, by decide⟩,⟨27100, by decide⟩,⟨27101, by decide⟩,⟨27102, by decide⟩,⟨27103, by decide⟩,⟨27104, by decide⟩,⟨27105, by decide⟩,⟨27106, by decide⟩,⟨27107, by decide⟩,⟨27108, by decide⟩,⟨27109, by decide⟩,⟨27110, by decide⟩,⟨27111, by decide⟩,⟨27112, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 26985 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 26985 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_26985
