import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55067`: IDs 55067 … 55194

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55067 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55067
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55067, by decide⟩,⟨55068, by decide⟩,⟨55069, by decide⟩,⟨55070, by decide⟩,⟨55071, by decide⟩,⟨55072, by decide⟩,⟨55073, by decide⟩,⟨55074, by decide⟩,⟨55075, by decide⟩,⟨55076, by decide⟩,⟨55077, by decide⟩,⟨55078, by decide⟩,⟨55079, by decide⟩,⟨55080, by decide⟩,⟨55081, by decide⟩,⟨55082, by decide⟩]
def part1 : List (Fin 77381) := [⟨55083, by decide⟩,⟨55084, by decide⟩,⟨55085, by decide⟩,⟨55086, by decide⟩,⟨55087, by decide⟩,⟨55088, by decide⟩,⟨55089, by decide⟩,⟨55090, by decide⟩,⟨55091, by decide⟩,⟨55092, by decide⟩,⟨55093, by decide⟩,⟨55094, by decide⟩,⟨55095, by decide⟩,⟨55096, by decide⟩,⟨55097, by decide⟩,⟨55098, by decide⟩]
def part2 : List (Fin 77381) := [⟨55099, by decide⟩,⟨55100, by decide⟩,⟨55101, by decide⟩,⟨55102, by decide⟩,⟨55103, by decide⟩,⟨55104, by decide⟩,⟨55105, by decide⟩,⟨55106, by decide⟩,⟨55107, by decide⟩,⟨55108, by decide⟩,⟨55109, by decide⟩,⟨55110, by decide⟩,⟨55111, by decide⟩,⟨55112, by decide⟩,⟨55113, by decide⟩,⟨55114, by decide⟩]
def part3 : List (Fin 77381) := [⟨55115, by decide⟩,⟨55116, by decide⟩,⟨55117, by decide⟩,⟨55118, by decide⟩,⟨55119, by decide⟩,⟨55120, by decide⟩,⟨55121, by decide⟩,⟨55122, by decide⟩,⟨55123, by decide⟩,⟨55124, by decide⟩,⟨55125, by decide⟩,⟨55126, by decide⟩,⟨55127, by decide⟩,⟨55128, by decide⟩,⟨55129, by decide⟩,⟨55130, by decide⟩]
def part4 : List (Fin 77381) := [⟨55131, by decide⟩,⟨55132, by decide⟩,⟨55133, by decide⟩,⟨55134, by decide⟩,⟨55135, by decide⟩,⟨55136, by decide⟩,⟨55137, by decide⟩,⟨55138, by decide⟩,⟨55139, by decide⟩,⟨55140, by decide⟩,⟨55141, by decide⟩,⟨55142, by decide⟩,⟨55143, by decide⟩,⟨55144, by decide⟩,⟨55145, by decide⟩,⟨55146, by decide⟩]
def part5 : List (Fin 77381) := [⟨55147, by decide⟩,⟨55148, by decide⟩,⟨55149, by decide⟩,⟨55150, by decide⟩,⟨55151, by decide⟩,⟨55152, by decide⟩,⟨55153, by decide⟩,⟨55154, by decide⟩,⟨55155, by decide⟩,⟨55156, by decide⟩,⟨55157, by decide⟩,⟨55158, by decide⟩,⟨55159, by decide⟩,⟨55160, by decide⟩,⟨55161, by decide⟩,⟨55162, by decide⟩]
def part6 : List (Fin 77381) := [⟨55163, by decide⟩,⟨55164, by decide⟩,⟨55165, by decide⟩,⟨55166, by decide⟩,⟨55167, by decide⟩,⟨55168, by decide⟩,⟨55169, by decide⟩,⟨55170, by decide⟩,⟨55171, by decide⟩,⟨55172, by decide⟩,⟨55173, by decide⟩,⟨55174, by decide⟩,⟨55175, by decide⟩,⟨55176, by decide⟩,⟨55177, by decide⟩,⟨55178, by decide⟩]
def part7 : List (Fin 77381) := [⟨55179, by decide⟩,⟨55180, by decide⟩,⟨55181, by decide⟩,⟨55182, by decide⟩,⟨55183, by decide⟩,⟨55184, by decide⟩,⟨55185, by decide⟩,⟨55186, by decide⟩,⟨55187, by decide⟩,⟨55188, by decide⟩,⟨55189, by decide⟩,⟨55190, by decide⟩,⟨55191, by decide⟩,⟨55192, by decide⟩,⟨55193, by decide⟩,⟨55194, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55067 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55067 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55067
