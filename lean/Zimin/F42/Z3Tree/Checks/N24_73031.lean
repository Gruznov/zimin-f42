import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_73031`: IDs 73031 … 73158

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 73031 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_73031
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨73031, by decide⟩,⟨73032, by decide⟩,⟨73033, by decide⟩,⟨73034, by decide⟩,⟨73035, by decide⟩,⟨73036, by decide⟩,⟨73037, by decide⟩,⟨73038, by decide⟩,⟨73039, by decide⟩,⟨73040, by decide⟩,⟨73041, by decide⟩,⟨73042, by decide⟩,⟨73043, by decide⟩,⟨73044, by decide⟩,⟨73045, by decide⟩,⟨73046, by decide⟩]
def part1 : List (Fin 77381) := [⟨73047, by decide⟩,⟨73048, by decide⟩,⟨73049, by decide⟩,⟨73050, by decide⟩,⟨73051, by decide⟩,⟨73052, by decide⟩,⟨73053, by decide⟩,⟨73054, by decide⟩,⟨73055, by decide⟩,⟨73056, by decide⟩,⟨73057, by decide⟩,⟨73058, by decide⟩,⟨73059, by decide⟩,⟨73060, by decide⟩,⟨73061, by decide⟩,⟨73062, by decide⟩]
def part2 : List (Fin 77381) := [⟨73063, by decide⟩,⟨73064, by decide⟩,⟨73065, by decide⟩,⟨73066, by decide⟩,⟨73067, by decide⟩,⟨73068, by decide⟩,⟨73069, by decide⟩,⟨73070, by decide⟩,⟨73071, by decide⟩,⟨73072, by decide⟩,⟨73073, by decide⟩,⟨73074, by decide⟩,⟨73075, by decide⟩,⟨73076, by decide⟩,⟨73077, by decide⟩,⟨73078, by decide⟩]
def part3 : List (Fin 77381) := [⟨73079, by decide⟩,⟨73080, by decide⟩,⟨73081, by decide⟩,⟨73082, by decide⟩,⟨73083, by decide⟩,⟨73084, by decide⟩,⟨73085, by decide⟩,⟨73086, by decide⟩,⟨73087, by decide⟩,⟨73088, by decide⟩,⟨73089, by decide⟩,⟨73090, by decide⟩,⟨73091, by decide⟩,⟨73092, by decide⟩,⟨73093, by decide⟩,⟨73094, by decide⟩]
def part4 : List (Fin 77381) := [⟨73095, by decide⟩,⟨73096, by decide⟩,⟨73097, by decide⟩,⟨73098, by decide⟩,⟨73099, by decide⟩,⟨73100, by decide⟩,⟨73101, by decide⟩,⟨73102, by decide⟩,⟨73103, by decide⟩,⟨73104, by decide⟩,⟨73105, by decide⟩,⟨73106, by decide⟩,⟨73107, by decide⟩,⟨73108, by decide⟩,⟨73109, by decide⟩,⟨73110, by decide⟩]
def part5 : List (Fin 77381) := [⟨73111, by decide⟩,⟨73112, by decide⟩,⟨73113, by decide⟩,⟨73114, by decide⟩,⟨73115, by decide⟩,⟨73116, by decide⟩,⟨73117, by decide⟩,⟨73118, by decide⟩,⟨73119, by decide⟩,⟨73120, by decide⟩,⟨73121, by decide⟩,⟨73122, by decide⟩,⟨73123, by decide⟩,⟨73124, by decide⟩,⟨73125, by decide⟩,⟨73126, by decide⟩]
def part6 : List (Fin 77381) := [⟨73127, by decide⟩,⟨73128, by decide⟩,⟨73129, by decide⟩,⟨73130, by decide⟩,⟨73131, by decide⟩,⟨73132, by decide⟩,⟨73133, by decide⟩,⟨73134, by decide⟩,⟨73135, by decide⟩,⟨73136, by decide⟩,⟨73137, by decide⟩,⟨73138, by decide⟩,⟨73139, by decide⟩,⟨73140, by decide⟩,⟨73141, by decide⟩,⟨73142, by decide⟩]
def part7 : List (Fin 77381) := [⟨73143, by decide⟩,⟨73144, by decide⟩,⟨73145, by decide⟩,⟨73146, by decide⟩,⟨73147, by decide⟩,⟨73148, by decide⟩,⟨73149, by decide⟩,⟨73150, by decide⟩,⟨73151, by decide⟩,⟨73152, by decide⟩,⟨73153, by decide⟩,⟨73154, by decide⟩,⟨73155, by decide⟩,⟨73156, by decide⟩,⟨73157, by decide⟩,⟨73158, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 73031 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 73031 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_73031
