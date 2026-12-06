import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55963`: IDs 55963 … 56090

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55963 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55963
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55963, by decide⟩,⟨55964, by decide⟩,⟨55965, by decide⟩,⟨55966, by decide⟩,⟨55967, by decide⟩,⟨55968, by decide⟩,⟨55969, by decide⟩,⟨55970, by decide⟩,⟨55971, by decide⟩,⟨55972, by decide⟩,⟨55973, by decide⟩,⟨55974, by decide⟩,⟨55975, by decide⟩,⟨55976, by decide⟩,⟨55977, by decide⟩,⟨55978, by decide⟩]
def part1 : List (Fin 77381) := [⟨55979, by decide⟩,⟨55980, by decide⟩,⟨55981, by decide⟩,⟨55982, by decide⟩,⟨55983, by decide⟩,⟨55984, by decide⟩,⟨55985, by decide⟩,⟨55986, by decide⟩,⟨55987, by decide⟩,⟨55988, by decide⟩,⟨55989, by decide⟩,⟨55990, by decide⟩,⟨55991, by decide⟩,⟨55992, by decide⟩,⟨55993, by decide⟩,⟨55994, by decide⟩]
def part2 : List (Fin 77381) := [⟨55995, by decide⟩,⟨55996, by decide⟩,⟨55997, by decide⟩,⟨55998, by decide⟩,⟨55999, by decide⟩,⟨56000, by decide⟩,⟨56001, by decide⟩,⟨56002, by decide⟩,⟨56003, by decide⟩,⟨56004, by decide⟩,⟨56005, by decide⟩,⟨56006, by decide⟩,⟨56007, by decide⟩,⟨56008, by decide⟩,⟨56009, by decide⟩,⟨56010, by decide⟩]
def part3 : List (Fin 77381) := [⟨56011, by decide⟩,⟨56012, by decide⟩,⟨56013, by decide⟩,⟨56014, by decide⟩,⟨56015, by decide⟩,⟨56016, by decide⟩,⟨56017, by decide⟩,⟨56018, by decide⟩,⟨56019, by decide⟩,⟨56020, by decide⟩,⟨56021, by decide⟩,⟨56022, by decide⟩,⟨56023, by decide⟩,⟨56024, by decide⟩,⟨56025, by decide⟩,⟨56026, by decide⟩]
def part4 : List (Fin 77381) := [⟨56027, by decide⟩,⟨56028, by decide⟩,⟨56029, by decide⟩,⟨56030, by decide⟩,⟨56031, by decide⟩,⟨56032, by decide⟩,⟨56033, by decide⟩,⟨56034, by decide⟩,⟨56035, by decide⟩,⟨56036, by decide⟩,⟨56037, by decide⟩,⟨56038, by decide⟩,⟨56039, by decide⟩,⟨56040, by decide⟩,⟨56041, by decide⟩,⟨56042, by decide⟩]
def part5 : List (Fin 77381) := [⟨56043, by decide⟩,⟨56044, by decide⟩,⟨56045, by decide⟩,⟨56046, by decide⟩,⟨56047, by decide⟩,⟨56048, by decide⟩,⟨56049, by decide⟩,⟨56050, by decide⟩,⟨56051, by decide⟩,⟨56052, by decide⟩,⟨56053, by decide⟩,⟨56054, by decide⟩,⟨56055, by decide⟩,⟨56056, by decide⟩,⟨56057, by decide⟩,⟨56058, by decide⟩]
def part6 : List (Fin 77381) := [⟨56059, by decide⟩,⟨56060, by decide⟩,⟨56061, by decide⟩,⟨56062, by decide⟩,⟨56063, by decide⟩,⟨56064, by decide⟩,⟨56065, by decide⟩,⟨56066, by decide⟩,⟨56067, by decide⟩,⟨56068, by decide⟩,⟨56069, by decide⟩,⟨56070, by decide⟩,⟨56071, by decide⟩,⟨56072, by decide⟩,⟨56073, by decide⟩,⟨56074, by decide⟩]
def part7 : List (Fin 77381) := [⟨56075, by decide⟩,⟨56076, by decide⟩,⟨56077, by decide⟩,⟨56078, by decide⟩,⟨56079, by decide⟩,⟨56080, by decide⟩,⟨56081, by decide⟩,⟨56082, by decide⟩,⟨56083, by decide⟩,⟨56084, by decide⟩,⟨56085, by decide⟩,⟨56086, by decide⟩,⟨56087, by decide⟩,⟨56088, by decide⟩,⟨56089, by decide⟩,⟨56090, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55963 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55963 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55963
