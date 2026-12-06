import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48979`: IDs 48979 … 49106

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48979 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48979
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48979, by decide⟩,⟨48980, by decide⟩,⟨48981, by decide⟩,⟨48982, by decide⟩,⟨48983, by decide⟩,⟨48984, by decide⟩,⟨48985, by decide⟩,⟨48986, by decide⟩,⟨48987, by decide⟩,⟨48988, by decide⟩,⟨48989, by decide⟩,⟨48990, by decide⟩,⟨48991, by decide⟩,⟨48992, by decide⟩,⟨48993, by decide⟩,⟨48994, by decide⟩]
def part1 : List (Fin 77381) := [⟨48995, by decide⟩,⟨48996, by decide⟩,⟨48997, by decide⟩,⟨48998, by decide⟩,⟨48999, by decide⟩,⟨49000, by decide⟩,⟨49001, by decide⟩,⟨49002, by decide⟩,⟨49003, by decide⟩,⟨49004, by decide⟩,⟨49005, by decide⟩,⟨49006, by decide⟩,⟨49007, by decide⟩,⟨49008, by decide⟩,⟨49009, by decide⟩,⟨49010, by decide⟩]
def part2 : List (Fin 77381) := [⟨49011, by decide⟩,⟨49012, by decide⟩,⟨49013, by decide⟩,⟨49014, by decide⟩,⟨49015, by decide⟩,⟨49016, by decide⟩,⟨49017, by decide⟩,⟨49018, by decide⟩,⟨49019, by decide⟩,⟨49020, by decide⟩,⟨49021, by decide⟩,⟨49022, by decide⟩,⟨49023, by decide⟩,⟨49024, by decide⟩,⟨49025, by decide⟩,⟨49026, by decide⟩]
def part3 : List (Fin 77381) := [⟨49027, by decide⟩,⟨49028, by decide⟩,⟨49029, by decide⟩,⟨49030, by decide⟩,⟨49031, by decide⟩,⟨49032, by decide⟩,⟨49033, by decide⟩,⟨49034, by decide⟩,⟨49035, by decide⟩,⟨49036, by decide⟩,⟨49037, by decide⟩,⟨49038, by decide⟩,⟨49039, by decide⟩,⟨49040, by decide⟩,⟨49041, by decide⟩,⟨49042, by decide⟩]
def part4 : List (Fin 77381) := [⟨49043, by decide⟩,⟨49044, by decide⟩,⟨49045, by decide⟩,⟨49046, by decide⟩,⟨49047, by decide⟩,⟨49048, by decide⟩,⟨49049, by decide⟩,⟨49050, by decide⟩,⟨49051, by decide⟩,⟨49052, by decide⟩,⟨49053, by decide⟩,⟨49054, by decide⟩,⟨49055, by decide⟩,⟨49056, by decide⟩,⟨49057, by decide⟩,⟨49058, by decide⟩]
def part5 : List (Fin 77381) := [⟨49059, by decide⟩,⟨49060, by decide⟩,⟨49061, by decide⟩,⟨49062, by decide⟩,⟨49063, by decide⟩,⟨49064, by decide⟩,⟨49065, by decide⟩,⟨49066, by decide⟩,⟨49067, by decide⟩,⟨49068, by decide⟩,⟨49069, by decide⟩,⟨49070, by decide⟩,⟨49071, by decide⟩,⟨49072, by decide⟩,⟨49073, by decide⟩,⟨49074, by decide⟩]
def part6 : List (Fin 77381) := [⟨49075, by decide⟩,⟨49076, by decide⟩,⟨49077, by decide⟩,⟨49078, by decide⟩,⟨49079, by decide⟩,⟨49080, by decide⟩,⟨49081, by decide⟩,⟨49082, by decide⟩,⟨49083, by decide⟩,⟨49084, by decide⟩,⟨49085, by decide⟩,⟨49086, by decide⟩,⟨49087, by decide⟩,⟨49088, by decide⟩,⟨49089, by decide⟩,⟨49090, by decide⟩]
def part7 : List (Fin 77381) := [⟨49091, by decide⟩,⟨49092, by decide⟩,⟨49093, by decide⟩,⟨49094, by decide⟩,⟨49095, by decide⟩,⟨49096, by decide⟩,⟨49097, by decide⟩,⟨49098, by decide⟩,⟨49099, by decide⟩,⟨49100, by decide⟩,⟨49101, by decide⟩,⟨49102, by decide⟩,⟨49103, by decide⟩,⟨49104, by decide⟩,⟨49105, by decide⟩,⟨49106, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48979 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48979 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48979
