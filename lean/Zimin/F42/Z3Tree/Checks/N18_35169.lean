import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_35169`: IDs 35169 … 35296

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 35169 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_35169
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨35169, by decide⟩,⟨35170, by decide⟩,⟨35171, by decide⟩,⟨35172, by decide⟩,⟨35173, by decide⟩,⟨35174, by decide⟩,⟨35175, by decide⟩,⟨35176, by decide⟩,⟨35177, by decide⟩,⟨35178, by decide⟩,⟨35179, by decide⟩,⟨35180, by decide⟩,⟨35181, by decide⟩,⟨35182, by decide⟩,⟨35183, by decide⟩,⟨35184, by decide⟩]
def part1 : List (Fin 77381) := [⟨35185, by decide⟩,⟨35186, by decide⟩,⟨35187, by decide⟩,⟨35188, by decide⟩,⟨35189, by decide⟩,⟨35190, by decide⟩,⟨35191, by decide⟩,⟨35192, by decide⟩,⟨35193, by decide⟩,⟨35194, by decide⟩,⟨35195, by decide⟩,⟨35196, by decide⟩,⟨35197, by decide⟩,⟨35198, by decide⟩,⟨35199, by decide⟩,⟨35200, by decide⟩]
def part2 : List (Fin 77381) := [⟨35201, by decide⟩,⟨35202, by decide⟩,⟨35203, by decide⟩,⟨35204, by decide⟩,⟨35205, by decide⟩,⟨35206, by decide⟩,⟨35207, by decide⟩,⟨35208, by decide⟩,⟨35209, by decide⟩,⟨35210, by decide⟩,⟨35211, by decide⟩,⟨35212, by decide⟩,⟨35213, by decide⟩,⟨35214, by decide⟩,⟨35215, by decide⟩,⟨35216, by decide⟩]
def part3 : List (Fin 77381) := [⟨35217, by decide⟩,⟨35218, by decide⟩,⟨35219, by decide⟩,⟨35220, by decide⟩,⟨35221, by decide⟩,⟨35222, by decide⟩,⟨35223, by decide⟩,⟨35224, by decide⟩,⟨35225, by decide⟩,⟨35226, by decide⟩,⟨35227, by decide⟩,⟨35228, by decide⟩,⟨35229, by decide⟩,⟨35230, by decide⟩,⟨35231, by decide⟩,⟨35232, by decide⟩]
def part4 : List (Fin 77381) := [⟨35233, by decide⟩,⟨35234, by decide⟩,⟨35235, by decide⟩,⟨35236, by decide⟩,⟨35237, by decide⟩,⟨35238, by decide⟩,⟨35239, by decide⟩,⟨35240, by decide⟩,⟨35241, by decide⟩,⟨35242, by decide⟩,⟨35243, by decide⟩,⟨35244, by decide⟩,⟨35245, by decide⟩,⟨35246, by decide⟩,⟨35247, by decide⟩,⟨35248, by decide⟩]
def part5 : List (Fin 77381) := [⟨35249, by decide⟩,⟨35250, by decide⟩,⟨35251, by decide⟩,⟨35252, by decide⟩,⟨35253, by decide⟩,⟨35254, by decide⟩,⟨35255, by decide⟩,⟨35256, by decide⟩,⟨35257, by decide⟩,⟨35258, by decide⟩,⟨35259, by decide⟩,⟨35260, by decide⟩,⟨35261, by decide⟩,⟨35262, by decide⟩,⟨35263, by decide⟩,⟨35264, by decide⟩]
def part6 : List (Fin 77381) := [⟨35265, by decide⟩,⟨35266, by decide⟩,⟨35267, by decide⟩,⟨35268, by decide⟩,⟨35269, by decide⟩,⟨35270, by decide⟩,⟨35271, by decide⟩,⟨35272, by decide⟩,⟨35273, by decide⟩,⟨35274, by decide⟩,⟨35275, by decide⟩,⟨35276, by decide⟩,⟨35277, by decide⟩,⟨35278, by decide⟩,⟨35279, by decide⟩,⟨35280, by decide⟩]
def part7 : List (Fin 77381) := [⟨35281, by decide⟩,⟨35282, by decide⟩,⟨35283, by decide⟩,⟨35284, by decide⟩,⟨35285, by decide⟩,⟨35286, by decide⟩,⟨35287, by decide⟩,⟨35288, by decide⟩,⟨35289, by decide⟩,⟨35290, by decide⟩,⟨35291, by decide⟩,⟨35292, by decide⟩,⟨35293, by decide⟩,⟨35294, by decide⟩,⟨35295, by decide⟩,⟨35296, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 35169 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 35169 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_35169
