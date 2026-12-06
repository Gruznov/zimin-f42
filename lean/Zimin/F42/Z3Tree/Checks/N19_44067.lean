import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44067`: IDs 44067 … 44194

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44067 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44067
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44067, by decide⟩,⟨44068, by decide⟩,⟨44069, by decide⟩,⟨44070, by decide⟩,⟨44071, by decide⟩,⟨44072, by decide⟩,⟨44073, by decide⟩,⟨44074, by decide⟩,⟨44075, by decide⟩,⟨44076, by decide⟩,⟨44077, by decide⟩,⟨44078, by decide⟩,⟨44079, by decide⟩,⟨44080, by decide⟩,⟨44081, by decide⟩,⟨44082, by decide⟩]
def part1 : List (Fin 77381) := [⟨44083, by decide⟩,⟨44084, by decide⟩,⟨44085, by decide⟩,⟨44086, by decide⟩,⟨44087, by decide⟩,⟨44088, by decide⟩,⟨44089, by decide⟩,⟨44090, by decide⟩,⟨44091, by decide⟩,⟨44092, by decide⟩,⟨44093, by decide⟩,⟨44094, by decide⟩,⟨44095, by decide⟩,⟨44096, by decide⟩,⟨44097, by decide⟩,⟨44098, by decide⟩]
def part2 : List (Fin 77381) := [⟨44099, by decide⟩,⟨44100, by decide⟩,⟨44101, by decide⟩,⟨44102, by decide⟩,⟨44103, by decide⟩,⟨44104, by decide⟩,⟨44105, by decide⟩,⟨44106, by decide⟩,⟨44107, by decide⟩,⟨44108, by decide⟩,⟨44109, by decide⟩,⟨44110, by decide⟩,⟨44111, by decide⟩,⟨44112, by decide⟩,⟨44113, by decide⟩,⟨44114, by decide⟩]
def part3 : List (Fin 77381) := [⟨44115, by decide⟩,⟨44116, by decide⟩,⟨44117, by decide⟩,⟨44118, by decide⟩,⟨44119, by decide⟩,⟨44120, by decide⟩,⟨44121, by decide⟩,⟨44122, by decide⟩,⟨44123, by decide⟩,⟨44124, by decide⟩,⟨44125, by decide⟩,⟨44126, by decide⟩,⟨44127, by decide⟩,⟨44128, by decide⟩,⟨44129, by decide⟩,⟨44130, by decide⟩]
def part4 : List (Fin 77381) := [⟨44131, by decide⟩,⟨44132, by decide⟩,⟨44133, by decide⟩,⟨44134, by decide⟩,⟨44135, by decide⟩,⟨44136, by decide⟩,⟨44137, by decide⟩,⟨44138, by decide⟩,⟨44139, by decide⟩,⟨44140, by decide⟩,⟨44141, by decide⟩,⟨44142, by decide⟩,⟨44143, by decide⟩,⟨44144, by decide⟩,⟨44145, by decide⟩,⟨44146, by decide⟩]
def part5 : List (Fin 77381) := [⟨44147, by decide⟩,⟨44148, by decide⟩,⟨44149, by decide⟩,⟨44150, by decide⟩,⟨44151, by decide⟩,⟨44152, by decide⟩,⟨44153, by decide⟩,⟨44154, by decide⟩,⟨44155, by decide⟩,⟨44156, by decide⟩,⟨44157, by decide⟩,⟨44158, by decide⟩,⟨44159, by decide⟩,⟨44160, by decide⟩,⟨44161, by decide⟩,⟨44162, by decide⟩]
def part6 : List (Fin 77381) := [⟨44163, by decide⟩,⟨44164, by decide⟩,⟨44165, by decide⟩,⟨44166, by decide⟩,⟨44167, by decide⟩,⟨44168, by decide⟩,⟨44169, by decide⟩,⟨44170, by decide⟩,⟨44171, by decide⟩,⟨44172, by decide⟩,⟨44173, by decide⟩,⟨44174, by decide⟩,⟨44175, by decide⟩,⟨44176, by decide⟩,⟨44177, by decide⟩,⟨44178, by decide⟩]
def part7 : List (Fin 77381) := [⟨44179, by decide⟩,⟨44180, by decide⟩,⟨44181, by decide⟩,⟨44182, by decide⟩,⟨44183, by decide⟩,⟨44184, by decide⟩,⟨44185, by decide⟩,⟨44186, by decide⟩,⟨44187, by decide⟩,⟨44188, by decide⟩,⟨44189, by decide⟩,⟨44190, by decide⟩,⟨44191, by decide⟩,⟨44192, by decide⟩,⟨44193, by decide⟩,⟨44194, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44067 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44067 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44067
