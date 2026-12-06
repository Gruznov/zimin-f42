import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_72155`: IDs 72155 … 72282

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72155 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_72155
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72155, by decide⟩,⟨72156, by decide⟩,⟨72157, by decide⟩,⟨72158, by decide⟩,⟨72159, by decide⟩,⟨72160, by decide⟩,⟨72161, by decide⟩,⟨72162, by decide⟩,⟨72163, by decide⟩,⟨72164, by decide⟩,⟨72165, by decide⟩,⟨72166, by decide⟩,⟨72167, by decide⟩,⟨72168, by decide⟩,⟨72169, by decide⟩,⟨72170, by decide⟩]
def part1 : List (Fin 77381) := [⟨72171, by decide⟩,⟨72172, by decide⟩,⟨72173, by decide⟩,⟨72174, by decide⟩,⟨72175, by decide⟩,⟨72176, by decide⟩,⟨72177, by decide⟩,⟨72178, by decide⟩,⟨72179, by decide⟩,⟨72180, by decide⟩,⟨72181, by decide⟩,⟨72182, by decide⟩,⟨72183, by decide⟩,⟨72184, by decide⟩,⟨72185, by decide⟩,⟨72186, by decide⟩]
def part2 : List (Fin 77381) := [⟨72187, by decide⟩,⟨72188, by decide⟩,⟨72189, by decide⟩,⟨72190, by decide⟩,⟨72191, by decide⟩,⟨72192, by decide⟩,⟨72193, by decide⟩,⟨72194, by decide⟩,⟨72195, by decide⟩,⟨72196, by decide⟩,⟨72197, by decide⟩,⟨72198, by decide⟩,⟨72199, by decide⟩,⟨72200, by decide⟩,⟨72201, by decide⟩,⟨72202, by decide⟩]
def part3 : List (Fin 77381) := [⟨72203, by decide⟩,⟨72204, by decide⟩,⟨72205, by decide⟩,⟨72206, by decide⟩,⟨72207, by decide⟩,⟨72208, by decide⟩,⟨72209, by decide⟩,⟨72210, by decide⟩,⟨72211, by decide⟩,⟨72212, by decide⟩,⟨72213, by decide⟩,⟨72214, by decide⟩,⟨72215, by decide⟩,⟨72216, by decide⟩,⟨72217, by decide⟩,⟨72218, by decide⟩]
def part4 : List (Fin 77381) := [⟨72219, by decide⟩,⟨72220, by decide⟩,⟨72221, by decide⟩,⟨72222, by decide⟩,⟨72223, by decide⟩,⟨72224, by decide⟩,⟨72225, by decide⟩,⟨72226, by decide⟩,⟨72227, by decide⟩,⟨72228, by decide⟩,⟨72229, by decide⟩,⟨72230, by decide⟩,⟨72231, by decide⟩,⟨72232, by decide⟩,⟨72233, by decide⟩,⟨72234, by decide⟩]
def part5 : List (Fin 77381) := [⟨72235, by decide⟩,⟨72236, by decide⟩,⟨72237, by decide⟩,⟨72238, by decide⟩,⟨72239, by decide⟩,⟨72240, by decide⟩,⟨72241, by decide⟩,⟨72242, by decide⟩,⟨72243, by decide⟩,⟨72244, by decide⟩,⟨72245, by decide⟩,⟨72246, by decide⟩,⟨72247, by decide⟩,⟨72248, by decide⟩,⟨72249, by decide⟩,⟨72250, by decide⟩]
def part6 : List (Fin 77381) := [⟨72251, by decide⟩,⟨72252, by decide⟩,⟨72253, by decide⟩,⟨72254, by decide⟩,⟨72255, by decide⟩,⟨72256, by decide⟩,⟨72257, by decide⟩,⟨72258, by decide⟩,⟨72259, by decide⟩,⟨72260, by decide⟩,⟨72261, by decide⟩,⟨72262, by decide⟩,⟨72263, by decide⟩,⟨72264, by decide⟩,⟨72265, by decide⟩,⟨72266, by decide⟩]
def part7 : List (Fin 77381) := [⟨72267, by decide⟩,⟨72268, by decide⟩,⟨72269, by decide⟩,⟨72270, by decide⟩,⟨72271, by decide⟩,⟨72272, by decide⟩,⟨72273, by decide⟩,⟨72274, by decide⟩,⟨72275, by decide⟩,⟨72276, by decide⟩,⟨72277, by decide⟩,⟨72278, by decide⟩,⟨72279, by decide⟩,⟨72280, by decide⟩,⟨72281, by decide⟩,⟨72282, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72155 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72155 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_72155
