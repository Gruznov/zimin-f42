import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_66243`: IDs 66243 … 66370

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 66243 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_66243
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨66243, by decide⟩,⟨66244, by decide⟩,⟨66245, by decide⟩,⟨66246, by decide⟩,⟨66247, by decide⟩,⟨66248, by decide⟩,⟨66249, by decide⟩,⟨66250, by decide⟩,⟨66251, by decide⟩,⟨66252, by decide⟩,⟨66253, by decide⟩,⟨66254, by decide⟩,⟨66255, by decide⟩,⟨66256, by decide⟩,⟨66257, by decide⟩,⟨66258, by decide⟩]
def part1 : List (Fin 77381) := [⟨66259, by decide⟩,⟨66260, by decide⟩,⟨66261, by decide⟩,⟨66262, by decide⟩,⟨66263, by decide⟩,⟨66264, by decide⟩,⟨66265, by decide⟩,⟨66266, by decide⟩,⟨66267, by decide⟩,⟨66268, by decide⟩,⟨66269, by decide⟩,⟨66270, by decide⟩,⟨66271, by decide⟩,⟨66272, by decide⟩,⟨66273, by decide⟩,⟨66274, by decide⟩]
def part2 : List (Fin 77381) := [⟨66275, by decide⟩,⟨66276, by decide⟩,⟨66277, by decide⟩,⟨66278, by decide⟩,⟨66279, by decide⟩,⟨66280, by decide⟩,⟨66281, by decide⟩,⟨66282, by decide⟩,⟨66283, by decide⟩,⟨66284, by decide⟩,⟨66285, by decide⟩,⟨66286, by decide⟩,⟨66287, by decide⟩,⟨66288, by decide⟩,⟨66289, by decide⟩,⟨66290, by decide⟩]
def part3 : List (Fin 77381) := [⟨66291, by decide⟩,⟨66292, by decide⟩,⟨66293, by decide⟩,⟨66294, by decide⟩,⟨66295, by decide⟩,⟨66296, by decide⟩,⟨66297, by decide⟩,⟨66298, by decide⟩,⟨66299, by decide⟩,⟨66300, by decide⟩,⟨66301, by decide⟩,⟨66302, by decide⟩,⟨66303, by decide⟩,⟨66304, by decide⟩,⟨66305, by decide⟩,⟨66306, by decide⟩]
def part4 : List (Fin 77381) := [⟨66307, by decide⟩,⟨66308, by decide⟩,⟨66309, by decide⟩,⟨66310, by decide⟩,⟨66311, by decide⟩,⟨66312, by decide⟩,⟨66313, by decide⟩,⟨66314, by decide⟩,⟨66315, by decide⟩,⟨66316, by decide⟩,⟨66317, by decide⟩,⟨66318, by decide⟩,⟨66319, by decide⟩,⟨66320, by decide⟩,⟨66321, by decide⟩,⟨66322, by decide⟩]
def part5 : List (Fin 77381) := [⟨66323, by decide⟩,⟨66324, by decide⟩,⟨66325, by decide⟩,⟨66326, by decide⟩,⟨66327, by decide⟩,⟨66328, by decide⟩,⟨66329, by decide⟩,⟨66330, by decide⟩,⟨66331, by decide⟩,⟨66332, by decide⟩,⟨66333, by decide⟩,⟨66334, by decide⟩,⟨66335, by decide⟩,⟨66336, by decide⟩,⟨66337, by decide⟩,⟨66338, by decide⟩]
def part6 : List (Fin 77381) := [⟨66339, by decide⟩,⟨66340, by decide⟩,⟨66341, by decide⟩,⟨66342, by decide⟩,⟨66343, by decide⟩,⟨66344, by decide⟩,⟨66345, by decide⟩,⟨66346, by decide⟩,⟨66347, by decide⟩,⟨66348, by decide⟩,⟨66349, by decide⟩,⟨66350, by decide⟩,⟨66351, by decide⟩,⟨66352, by decide⟩,⟨66353, by decide⟩,⟨66354, by decide⟩]
def part7 : List (Fin 77381) := [⟨66355, by decide⟩,⟨66356, by decide⟩,⟨66357, by decide⟩,⟨66358, by decide⟩,⟨66359, by decide⟩,⟨66360, by decide⟩,⟨66361, by decide⟩,⟨66362, by decide⟩,⟨66363, by decide⟩,⟨66364, by decide⟩,⟨66365, by decide⟩,⟨66366, by decide⟩,⟨66367, by decide⟩,⟨66368, by decide⟩,⟨66369, by decide⟩,⟨66370, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 66243 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 66243 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_66243
