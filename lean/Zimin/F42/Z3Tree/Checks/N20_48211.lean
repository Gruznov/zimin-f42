import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48211`: IDs 48211 … 48338

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48211 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48211
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48211, by decide⟩,⟨48212, by decide⟩,⟨48213, by decide⟩,⟨48214, by decide⟩,⟨48215, by decide⟩,⟨48216, by decide⟩,⟨48217, by decide⟩,⟨48218, by decide⟩,⟨48219, by decide⟩,⟨48220, by decide⟩,⟨48221, by decide⟩,⟨48222, by decide⟩,⟨48223, by decide⟩,⟨48224, by decide⟩,⟨48225, by decide⟩,⟨48226, by decide⟩]
def part1 : List (Fin 77381) := [⟨48227, by decide⟩,⟨48228, by decide⟩,⟨48229, by decide⟩,⟨48230, by decide⟩,⟨48231, by decide⟩,⟨48232, by decide⟩,⟨48233, by decide⟩,⟨48234, by decide⟩,⟨48235, by decide⟩,⟨48236, by decide⟩,⟨48237, by decide⟩,⟨48238, by decide⟩,⟨48239, by decide⟩,⟨48240, by decide⟩,⟨48241, by decide⟩,⟨48242, by decide⟩]
def part2 : List (Fin 77381) := [⟨48243, by decide⟩,⟨48244, by decide⟩,⟨48245, by decide⟩,⟨48246, by decide⟩,⟨48247, by decide⟩,⟨48248, by decide⟩,⟨48249, by decide⟩,⟨48250, by decide⟩,⟨48251, by decide⟩,⟨48252, by decide⟩,⟨48253, by decide⟩,⟨48254, by decide⟩,⟨48255, by decide⟩,⟨48256, by decide⟩,⟨48257, by decide⟩,⟨48258, by decide⟩]
def part3 : List (Fin 77381) := [⟨48259, by decide⟩,⟨48260, by decide⟩,⟨48261, by decide⟩,⟨48262, by decide⟩,⟨48263, by decide⟩,⟨48264, by decide⟩,⟨48265, by decide⟩,⟨48266, by decide⟩,⟨48267, by decide⟩,⟨48268, by decide⟩,⟨48269, by decide⟩,⟨48270, by decide⟩,⟨48271, by decide⟩,⟨48272, by decide⟩,⟨48273, by decide⟩,⟨48274, by decide⟩]
def part4 : List (Fin 77381) := [⟨48275, by decide⟩,⟨48276, by decide⟩,⟨48277, by decide⟩,⟨48278, by decide⟩,⟨48279, by decide⟩,⟨48280, by decide⟩,⟨48281, by decide⟩,⟨48282, by decide⟩,⟨48283, by decide⟩,⟨48284, by decide⟩,⟨48285, by decide⟩,⟨48286, by decide⟩,⟨48287, by decide⟩,⟨48288, by decide⟩,⟨48289, by decide⟩,⟨48290, by decide⟩]
def part5 : List (Fin 77381) := [⟨48291, by decide⟩,⟨48292, by decide⟩,⟨48293, by decide⟩,⟨48294, by decide⟩,⟨48295, by decide⟩,⟨48296, by decide⟩,⟨48297, by decide⟩,⟨48298, by decide⟩,⟨48299, by decide⟩,⟨48300, by decide⟩,⟨48301, by decide⟩,⟨48302, by decide⟩,⟨48303, by decide⟩,⟨48304, by decide⟩,⟨48305, by decide⟩,⟨48306, by decide⟩]
def part6 : List (Fin 77381) := [⟨48307, by decide⟩,⟨48308, by decide⟩,⟨48309, by decide⟩,⟨48310, by decide⟩,⟨48311, by decide⟩,⟨48312, by decide⟩,⟨48313, by decide⟩,⟨48314, by decide⟩,⟨48315, by decide⟩,⟨48316, by decide⟩,⟨48317, by decide⟩,⟨48318, by decide⟩,⟨48319, by decide⟩,⟨48320, by decide⟩,⟨48321, by decide⟩,⟨48322, by decide⟩]
def part7 : List (Fin 77381) := [⟨48323, by decide⟩,⟨48324, by decide⟩,⟨48325, by decide⟩,⟨48326, by decide⟩,⟨48327, by decide⟩,⟨48328, by decide⟩,⟨48329, by decide⟩,⟨48330, by decide⟩,⟨48331, by decide⟩,⟨48332, by decide⟩,⟨48333, by decide⟩,⟨48334, by decide⟩,⟨48335, by decide⟩,⟨48336, by decide⟩,⟨48337, by decide⟩,⟨48338, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48211 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48211 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48211
