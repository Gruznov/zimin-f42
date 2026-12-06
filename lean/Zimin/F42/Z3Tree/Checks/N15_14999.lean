import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14999`: IDs 14999 … 15114

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14999 116`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14999
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14999, by decide⟩,⟨15000, by decide⟩,⟨15001, by decide⟩,⟨15002, by decide⟩,⟨15003, by decide⟩,⟨15004, by decide⟩,⟨15005, by decide⟩,⟨15006, by decide⟩,⟨15007, by decide⟩,⟨15008, by decide⟩,⟨15009, by decide⟩,⟨15010, by decide⟩,⟨15011, by decide⟩,⟨15012, by decide⟩,⟨15013, by decide⟩,⟨15014, by decide⟩]
def part1 : List (Fin 77381) := [⟨15015, by decide⟩,⟨15016, by decide⟩,⟨15017, by decide⟩,⟨15018, by decide⟩,⟨15019, by decide⟩,⟨15020, by decide⟩,⟨15021, by decide⟩,⟨15022, by decide⟩,⟨15023, by decide⟩,⟨15024, by decide⟩,⟨15025, by decide⟩,⟨15026, by decide⟩,⟨15027, by decide⟩,⟨15028, by decide⟩,⟨15029, by decide⟩,⟨15030, by decide⟩]
def part2 : List (Fin 77381) := [⟨15031, by decide⟩,⟨15032, by decide⟩,⟨15033, by decide⟩,⟨15034, by decide⟩,⟨15035, by decide⟩,⟨15036, by decide⟩,⟨15037, by decide⟩,⟨15038, by decide⟩,⟨15039, by decide⟩,⟨15040, by decide⟩,⟨15041, by decide⟩,⟨15042, by decide⟩,⟨15043, by decide⟩,⟨15044, by decide⟩,⟨15045, by decide⟩,⟨15046, by decide⟩]
def part3 : List (Fin 77381) := [⟨15047, by decide⟩,⟨15048, by decide⟩,⟨15049, by decide⟩,⟨15050, by decide⟩,⟨15051, by decide⟩,⟨15052, by decide⟩,⟨15053, by decide⟩,⟨15054, by decide⟩,⟨15055, by decide⟩,⟨15056, by decide⟩,⟨15057, by decide⟩,⟨15058, by decide⟩,⟨15059, by decide⟩,⟨15060, by decide⟩,⟨15061, by decide⟩,⟨15062, by decide⟩]
def part4 : List (Fin 77381) := [⟨15063, by decide⟩,⟨15064, by decide⟩,⟨15065, by decide⟩,⟨15066, by decide⟩,⟨15067, by decide⟩,⟨15068, by decide⟩,⟨15069, by decide⟩,⟨15070, by decide⟩,⟨15071, by decide⟩,⟨15072, by decide⟩,⟨15073, by decide⟩,⟨15074, by decide⟩,⟨15075, by decide⟩,⟨15076, by decide⟩,⟨15077, by decide⟩,⟨15078, by decide⟩]
def part5 : List (Fin 77381) := [⟨15079, by decide⟩,⟨15080, by decide⟩,⟨15081, by decide⟩,⟨15082, by decide⟩,⟨15083, by decide⟩,⟨15084, by decide⟩,⟨15085, by decide⟩,⟨15086, by decide⟩,⟨15087, by decide⟩,⟨15088, by decide⟩,⟨15089, by decide⟩,⟨15090, by decide⟩,⟨15091, by decide⟩,⟨15092, by decide⟩,⟨15093, by decide⟩,⟨15094, by decide⟩]
def part6 : List (Fin 77381) := [⟨15095, by decide⟩,⟨15096, by decide⟩,⟨15097, by decide⟩,⟨15098, by decide⟩,⟨15099, by decide⟩,⟨15100, by decide⟩,⟨15101, by decide⟩,⟨15102, by decide⟩,⟨15103, by decide⟩,⟨15104, by decide⟩,⟨15105, by decide⟩,⟨15106, by decide⟩,⟨15107, by decide⟩,⟨15108, by decide⟩,⟨15109, by decide⟩,⟨15110, by decide⟩]
def part7 : List (Fin 77381) := [⟨15111, by decide⟩,⟨15112, by decide⟩,⟨15113, by decide⟩,⟨15114, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14999 116 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14999 116) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14999
