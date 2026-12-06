import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59163`: IDs 59163 … 59290

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59163 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59163
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59163, by decide⟩,⟨59164, by decide⟩,⟨59165, by decide⟩,⟨59166, by decide⟩,⟨59167, by decide⟩,⟨59168, by decide⟩,⟨59169, by decide⟩,⟨59170, by decide⟩,⟨59171, by decide⟩,⟨59172, by decide⟩,⟨59173, by decide⟩,⟨59174, by decide⟩,⟨59175, by decide⟩,⟨59176, by decide⟩,⟨59177, by decide⟩,⟨59178, by decide⟩]
def part1 : List (Fin 77381) := [⟨59179, by decide⟩,⟨59180, by decide⟩,⟨59181, by decide⟩,⟨59182, by decide⟩,⟨59183, by decide⟩,⟨59184, by decide⟩,⟨59185, by decide⟩,⟨59186, by decide⟩,⟨59187, by decide⟩,⟨59188, by decide⟩,⟨59189, by decide⟩,⟨59190, by decide⟩,⟨59191, by decide⟩,⟨59192, by decide⟩,⟨59193, by decide⟩,⟨59194, by decide⟩]
def part2 : List (Fin 77381) := [⟨59195, by decide⟩,⟨59196, by decide⟩,⟨59197, by decide⟩,⟨59198, by decide⟩,⟨59199, by decide⟩,⟨59200, by decide⟩,⟨59201, by decide⟩,⟨59202, by decide⟩,⟨59203, by decide⟩,⟨59204, by decide⟩,⟨59205, by decide⟩,⟨59206, by decide⟩,⟨59207, by decide⟩,⟨59208, by decide⟩,⟨59209, by decide⟩,⟨59210, by decide⟩]
def part3 : List (Fin 77381) := [⟨59211, by decide⟩,⟨59212, by decide⟩,⟨59213, by decide⟩,⟨59214, by decide⟩,⟨59215, by decide⟩,⟨59216, by decide⟩,⟨59217, by decide⟩,⟨59218, by decide⟩,⟨59219, by decide⟩,⟨59220, by decide⟩,⟨59221, by decide⟩,⟨59222, by decide⟩,⟨59223, by decide⟩,⟨59224, by decide⟩,⟨59225, by decide⟩,⟨59226, by decide⟩]
def part4 : List (Fin 77381) := [⟨59227, by decide⟩,⟨59228, by decide⟩,⟨59229, by decide⟩,⟨59230, by decide⟩,⟨59231, by decide⟩,⟨59232, by decide⟩,⟨59233, by decide⟩,⟨59234, by decide⟩,⟨59235, by decide⟩,⟨59236, by decide⟩,⟨59237, by decide⟩,⟨59238, by decide⟩,⟨59239, by decide⟩,⟨59240, by decide⟩,⟨59241, by decide⟩,⟨59242, by decide⟩]
def part5 : List (Fin 77381) := [⟨59243, by decide⟩,⟨59244, by decide⟩,⟨59245, by decide⟩,⟨59246, by decide⟩,⟨59247, by decide⟩,⟨59248, by decide⟩,⟨59249, by decide⟩,⟨59250, by decide⟩,⟨59251, by decide⟩,⟨59252, by decide⟩,⟨59253, by decide⟩,⟨59254, by decide⟩,⟨59255, by decide⟩,⟨59256, by decide⟩,⟨59257, by decide⟩,⟨59258, by decide⟩]
def part6 : List (Fin 77381) := [⟨59259, by decide⟩,⟨59260, by decide⟩,⟨59261, by decide⟩,⟨59262, by decide⟩,⟨59263, by decide⟩,⟨59264, by decide⟩,⟨59265, by decide⟩,⟨59266, by decide⟩,⟨59267, by decide⟩,⟨59268, by decide⟩,⟨59269, by decide⟩,⟨59270, by decide⟩,⟨59271, by decide⟩,⟨59272, by decide⟩,⟨59273, by decide⟩,⟨59274, by decide⟩]
def part7 : List (Fin 77381) := [⟨59275, by decide⟩,⟨59276, by decide⟩,⟨59277, by decide⟩,⟨59278, by decide⟩,⟨59279, by decide⟩,⟨59280, by decide⟩,⟨59281, by decide⟩,⟨59282, by decide⟩,⟨59283, by decide⟩,⟨59284, by decide⟩,⟨59285, by decide⟩,⟨59286, by decide⟩,⟨59287, by decide⟩,⟨59288, by decide⟩,⟨59289, by decide⟩,⟨59290, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59163 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59163 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59163
