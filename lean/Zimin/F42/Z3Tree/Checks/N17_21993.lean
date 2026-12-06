import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_21993`: IDs 21993 … 22120

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21993 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_21993
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21993, by decide⟩,⟨21994, by decide⟩,⟨21995, by decide⟩,⟨21996, by decide⟩,⟨21997, by decide⟩,⟨21998, by decide⟩,⟨21999, by decide⟩,⟨22000, by decide⟩,⟨22001, by decide⟩,⟨22002, by decide⟩,⟨22003, by decide⟩,⟨22004, by decide⟩,⟨22005, by decide⟩,⟨22006, by decide⟩,⟨22007, by decide⟩,⟨22008, by decide⟩]
def part1 : List (Fin 77381) := [⟨22009, by decide⟩,⟨22010, by decide⟩,⟨22011, by decide⟩,⟨22012, by decide⟩,⟨22013, by decide⟩,⟨22014, by decide⟩,⟨22015, by decide⟩,⟨22016, by decide⟩,⟨22017, by decide⟩,⟨22018, by decide⟩,⟨22019, by decide⟩,⟨22020, by decide⟩,⟨22021, by decide⟩,⟨22022, by decide⟩,⟨22023, by decide⟩,⟨22024, by decide⟩]
def part2 : List (Fin 77381) := [⟨22025, by decide⟩,⟨22026, by decide⟩,⟨22027, by decide⟩,⟨22028, by decide⟩,⟨22029, by decide⟩,⟨22030, by decide⟩,⟨22031, by decide⟩,⟨22032, by decide⟩,⟨22033, by decide⟩,⟨22034, by decide⟩,⟨22035, by decide⟩,⟨22036, by decide⟩,⟨22037, by decide⟩,⟨22038, by decide⟩,⟨22039, by decide⟩,⟨22040, by decide⟩]
def part3 : List (Fin 77381) := [⟨22041, by decide⟩,⟨22042, by decide⟩,⟨22043, by decide⟩,⟨22044, by decide⟩,⟨22045, by decide⟩,⟨22046, by decide⟩,⟨22047, by decide⟩,⟨22048, by decide⟩,⟨22049, by decide⟩,⟨22050, by decide⟩,⟨22051, by decide⟩,⟨22052, by decide⟩,⟨22053, by decide⟩,⟨22054, by decide⟩,⟨22055, by decide⟩,⟨22056, by decide⟩]
def part4 : List (Fin 77381) := [⟨22057, by decide⟩,⟨22058, by decide⟩,⟨22059, by decide⟩,⟨22060, by decide⟩,⟨22061, by decide⟩,⟨22062, by decide⟩,⟨22063, by decide⟩,⟨22064, by decide⟩,⟨22065, by decide⟩,⟨22066, by decide⟩,⟨22067, by decide⟩,⟨22068, by decide⟩,⟨22069, by decide⟩,⟨22070, by decide⟩,⟨22071, by decide⟩,⟨22072, by decide⟩]
def part5 : List (Fin 77381) := [⟨22073, by decide⟩,⟨22074, by decide⟩,⟨22075, by decide⟩,⟨22076, by decide⟩,⟨22077, by decide⟩,⟨22078, by decide⟩,⟨22079, by decide⟩,⟨22080, by decide⟩,⟨22081, by decide⟩,⟨22082, by decide⟩,⟨22083, by decide⟩,⟨22084, by decide⟩,⟨22085, by decide⟩,⟨22086, by decide⟩,⟨22087, by decide⟩,⟨22088, by decide⟩]
def part6 : List (Fin 77381) := [⟨22089, by decide⟩,⟨22090, by decide⟩,⟨22091, by decide⟩,⟨22092, by decide⟩,⟨22093, by decide⟩,⟨22094, by decide⟩,⟨22095, by decide⟩,⟨22096, by decide⟩,⟨22097, by decide⟩,⟨22098, by decide⟩,⟨22099, by decide⟩,⟨22100, by decide⟩,⟨22101, by decide⟩,⟨22102, by decide⟩,⟨22103, by decide⟩,⟨22104, by decide⟩]
def part7 : List (Fin 77381) := [⟨22105, by decide⟩,⟨22106, by decide⟩,⟨22107, by decide⟩,⟨22108, by decide⟩,⟨22109, by decide⟩,⟨22110, by decide⟩,⟨22111, by decide⟩,⟨22112, by decide⟩,⟨22113, by decide⟩,⟨22114, by decide⟩,⟨22115, by decide⟩,⟨22116, by decide⟩,⟨22117, by decide⟩,⟨22118, by decide⟩,⟨22119, by decide⟩,⟨22120, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 21993 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21993 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_21993
