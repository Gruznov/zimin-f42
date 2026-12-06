import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_53203`: IDs 53203 … 53330

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 53203 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_53203
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨53203, by decide⟩,⟨53204, by decide⟩,⟨53205, by decide⟩,⟨53206, by decide⟩,⟨53207, by decide⟩,⟨53208, by decide⟩,⟨53209, by decide⟩,⟨53210, by decide⟩,⟨53211, by decide⟩,⟨53212, by decide⟩,⟨53213, by decide⟩,⟨53214, by decide⟩,⟨53215, by decide⟩,⟨53216, by decide⟩,⟨53217, by decide⟩,⟨53218, by decide⟩]
def part1 : List (Fin 77381) := [⟨53219, by decide⟩,⟨53220, by decide⟩,⟨53221, by decide⟩,⟨53222, by decide⟩,⟨53223, by decide⟩,⟨53224, by decide⟩,⟨53225, by decide⟩,⟨53226, by decide⟩,⟨53227, by decide⟩,⟨53228, by decide⟩,⟨53229, by decide⟩,⟨53230, by decide⟩,⟨53231, by decide⟩,⟨53232, by decide⟩,⟨53233, by decide⟩,⟨53234, by decide⟩]
def part2 : List (Fin 77381) := [⟨53235, by decide⟩,⟨53236, by decide⟩,⟨53237, by decide⟩,⟨53238, by decide⟩,⟨53239, by decide⟩,⟨53240, by decide⟩,⟨53241, by decide⟩,⟨53242, by decide⟩,⟨53243, by decide⟩,⟨53244, by decide⟩,⟨53245, by decide⟩,⟨53246, by decide⟩,⟨53247, by decide⟩,⟨53248, by decide⟩,⟨53249, by decide⟩,⟨53250, by decide⟩]
def part3 : List (Fin 77381) := [⟨53251, by decide⟩,⟨53252, by decide⟩,⟨53253, by decide⟩,⟨53254, by decide⟩,⟨53255, by decide⟩,⟨53256, by decide⟩,⟨53257, by decide⟩,⟨53258, by decide⟩,⟨53259, by decide⟩,⟨53260, by decide⟩,⟨53261, by decide⟩,⟨53262, by decide⟩,⟨53263, by decide⟩,⟨53264, by decide⟩,⟨53265, by decide⟩,⟨53266, by decide⟩]
def part4 : List (Fin 77381) := [⟨53267, by decide⟩,⟨53268, by decide⟩,⟨53269, by decide⟩,⟨53270, by decide⟩,⟨53271, by decide⟩,⟨53272, by decide⟩,⟨53273, by decide⟩,⟨53274, by decide⟩,⟨53275, by decide⟩,⟨53276, by decide⟩,⟨53277, by decide⟩,⟨53278, by decide⟩,⟨53279, by decide⟩,⟨53280, by decide⟩,⟨53281, by decide⟩,⟨53282, by decide⟩]
def part5 : List (Fin 77381) := [⟨53283, by decide⟩,⟨53284, by decide⟩,⟨53285, by decide⟩,⟨53286, by decide⟩,⟨53287, by decide⟩,⟨53288, by decide⟩,⟨53289, by decide⟩,⟨53290, by decide⟩,⟨53291, by decide⟩,⟨53292, by decide⟩,⟨53293, by decide⟩,⟨53294, by decide⟩,⟨53295, by decide⟩,⟨53296, by decide⟩,⟨53297, by decide⟩,⟨53298, by decide⟩]
def part6 : List (Fin 77381) := [⟨53299, by decide⟩,⟨53300, by decide⟩,⟨53301, by decide⟩,⟨53302, by decide⟩,⟨53303, by decide⟩,⟨53304, by decide⟩,⟨53305, by decide⟩,⟨53306, by decide⟩,⟨53307, by decide⟩,⟨53308, by decide⟩,⟨53309, by decide⟩,⟨53310, by decide⟩,⟨53311, by decide⟩,⟨53312, by decide⟩,⟨53313, by decide⟩,⟨53314, by decide⟩]
def part7 : List (Fin 77381) := [⟨53315, by decide⟩,⟨53316, by decide⟩,⟨53317, by decide⟩,⟨53318, by decide⟩,⟨53319, by decide⟩,⟨53320, by decide⟩,⟨53321, by decide⟩,⟨53322, by decide⟩,⟨53323, by decide⟩,⟨53324, by decide⟩,⟨53325, by decide⟩,⟨53326, by decide⟩,⟨53327, by decide⟩,⟨53328, by decide⟩,⟨53329, by decide⟩,⟨53330, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 53203 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 53203 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_53203
