import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_45987`: IDs 45987 … 46114

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 45987 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_45987
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨45987, by decide⟩,⟨45988, by decide⟩,⟨45989, by decide⟩,⟨45990, by decide⟩,⟨45991, by decide⟩,⟨45992, by decide⟩,⟨45993, by decide⟩,⟨45994, by decide⟩,⟨45995, by decide⟩,⟨45996, by decide⟩,⟨45997, by decide⟩,⟨45998, by decide⟩,⟨45999, by decide⟩,⟨46000, by decide⟩,⟨46001, by decide⟩,⟨46002, by decide⟩]
def part1 : List (Fin 77381) := [⟨46003, by decide⟩,⟨46004, by decide⟩,⟨46005, by decide⟩,⟨46006, by decide⟩,⟨46007, by decide⟩,⟨46008, by decide⟩,⟨46009, by decide⟩,⟨46010, by decide⟩,⟨46011, by decide⟩,⟨46012, by decide⟩,⟨46013, by decide⟩,⟨46014, by decide⟩,⟨46015, by decide⟩,⟨46016, by decide⟩,⟨46017, by decide⟩,⟨46018, by decide⟩]
def part2 : List (Fin 77381) := [⟨46019, by decide⟩,⟨46020, by decide⟩,⟨46021, by decide⟩,⟨46022, by decide⟩,⟨46023, by decide⟩,⟨46024, by decide⟩,⟨46025, by decide⟩,⟨46026, by decide⟩,⟨46027, by decide⟩,⟨46028, by decide⟩,⟨46029, by decide⟩,⟨46030, by decide⟩,⟨46031, by decide⟩,⟨46032, by decide⟩,⟨46033, by decide⟩,⟨46034, by decide⟩]
def part3 : List (Fin 77381) := [⟨46035, by decide⟩,⟨46036, by decide⟩,⟨46037, by decide⟩,⟨46038, by decide⟩,⟨46039, by decide⟩,⟨46040, by decide⟩,⟨46041, by decide⟩,⟨46042, by decide⟩,⟨46043, by decide⟩,⟨46044, by decide⟩,⟨46045, by decide⟩,⟨46046, by decide⟩,⟨46047, by decide⟩,⟨46048, by decide⟩,⟨46049, by decide⟩,⟨46050, by decide⟩]
def part4 : List (Fin 77381) := [⟨46051, by decide⟩,⟨46052, by decide⟩,⟨46053, by decide⟩,⟨46054, by decide⟩,⟨46055, by decide⟩,⟨46056, by decide⟩,⟨46057, by decide⟩,⟨46058, by decide⟩,⟨46059, by decide⟩,⟨46060, by decide⟩,⟨46061, by decide⟩,⟨46062, by decide⟩,⟨46063, by decide⟩,⟨46064, by decide⟩,⟨46065, by decide⟩,⟨46066, by decide⟩]
def part5 : List (Fin 77381) := [⟨46067, by decide⟩,⟨46068, by decide⟩,⟨46069, by decide⟩,⟨46070, by decide⟩,⟨46071, by decide⟩,⟨46072, by decide⟩,⟨46073, by decide⟩,⟨46074, by decide⟩,⟨46075, by decide⟩,⟨46076, by decide⟩,⟨46077, by decide⟩,⟨46078, by decide⟩,⟨46079, by decide⟩,⟨46080, by decide⟩,⟨46081, by decide⟩,⟨46082, by decide⟩]
def part6 : List (Fin 77381) := [⟨46083, by decide⟩,⟨46084, by decide⟩,⟨46085, by decide⟩,⟨46086, by decide⟩,⟨46087, by decide⟩,⟨46088, by decide⟩,⟨46089, by decide⟩,⟨46090, by decide⟩,⟨46091, by decide⟩,⟨46092, by decide⟩,⟨46093, by decide⟩,⟨46094, by decide⟩,⟨46095, by decide⟩,⟨46096, by decide⟩,⟨46097, by decide⟩,⟨46098, by decide⟩]
def part7 : List (Fin 77381) := [⟨46099, by decide⟩,⟨46100, by decide⟩,⟨46101, by decide⟩,⟨46102, by decide⟩,⟨46103, by decide⟩,⟨46104, by decide⟩,⟨46105, by decide⟩,⟨46106, by decide⟩,⟨46107, by decide⟩,⟨46108, by decide⟩,⟨46109, by decide⟩,⟨46110, by decide⟩,⟨46111, by decide⟩,⟨46112, by decide⟩,⟨46113, by decide⟩,⟨46114, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 45987 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 45987 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_45987
