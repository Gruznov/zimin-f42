import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61211`: IDs 61211 … 61338

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61211 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61211
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61211, by decide⟩,⟨61212, by decide⟩,⟨61213, by decide⟩,⟨61214, by decide⟩,⟨61215, by decide⟩,⟨61216, by decide⟩,⟨61217, by decide⟩,⟨61218, by decide⟩,⟨61219, by decide⟩,⟨61220, by decide⟩,⟨61221, by decide⟩,⟨61222, by decide⟩,⟨61223, by decide⟩,⟨61224, by decide⟩,⟨61225, by decide⟩,⟨61226, by decide⟩]
def part1 : List (Fin 77381) := [⟨61227, by decide⟩,⟨61228, by decide⟩,⟨61229, by decide⟩,⟨61230, by decide⟩,⟨61231, by decide⟩,⟨61232, by decide⟩,⟨61233, by decide⟩,⟨61234, by decide⟩,⟨61235, by decide⟩,⟨61236, by decide⟩,⟨61237, by decide⟩,⟨61238, by decide⟩,⟨61239, by decide⟩,⟨61240, by decide⟩,⟨61241, by decide⟩,⟨61242, by decide⟩]
def part2 : List (Fin 77381) := [⟨61243, by decide⟩,⟨61244, by decide⟩,⟨61245, by decide⟩,⟨61246, by decide⟩,⟨61247, by decide⟩,⟨61248, by decide⟩,⟨61249, by decide⟩,⟨61250, by decide⟩,⟨61251, by decide⟩,⟨61252, by decide⟩,⟨61253, by decide⟩,⟨61254, by decide⟩,⟨61255, by decide⟩,⟨61256, by decide⟩,⟨61257, by decide⟩,⟨61258, by decide⟩]
def part3 : List (Fin 77381) := [⟨61259, by decide⟩,⟨61260, by decide⟩,⟨61261, by decide⟩,⟨61262, by decide⟩,⟨61263, by decide⟩,⟨61264, by decide⟩,⟨61265, by decide⟩,⟨61266, by decide⟩,⟨61267, by decide⟩,⟨61268, by decide⟩,⟨61269, by decide⟩,⟨61270, by decide⟩,⟨61271, by decide⟩,⟨61272, by decide⟩,⟨61273, by decide⟩,⟨61274, by decide⟩]
def part4 : List (Fin 77381) := [⟨61275, by decide⟩,⟨61276, by decide⟩,⟨61277, by decide⟩,⟨61278, by decide⟩,⟨61279, by decide⟩,⟨61280, by decide⟩,⟨61281, by decide⟩,⟨61282, by decide⟩,⟨61283, by decide⟩,⟨61284, by decide⟩,⟨61285, by decide⟩,⟨61286, by decide⟩,⟨61287, by decide⟩,⟨61288, by decide⟩,⟨61289, by decide⟩,⟨61290, by decide⟩]
def part5 : List (Fin 77381) := [⟨61291, by decide⟩,⟨61292, by decide⟩,⟨61293, by decide⟩,⟨61294, by decide⟩,⟨61295, by decide⟩,⟨61296, by decide⟩,⟨61297, by decide⟩,⟨61298, by decide⟩,⟨61299, by decide⟩,⟨61300, by decide⟩,⟨61301, by decide⟩,⟨61302, by decide⟩,⟨61303, by decide⟩,⟨61304, by decide⟩,⟨61305, by decide⟩,⟨61306, by decide⟩]
def part6 : List (Fin 77381) := [⟨61307, by decide⟩,⟨61308, by decide⟩,⟨61309, by decide⟩,⟨61310, by decide⟩,⟨61311, by decide⟩,⟨61312, by decide⟩,⟨61313, by decide⟩,⟨61314, by decide⟩,⟨61315, by decide⟩,⟨61316, by decide⟩,⟨61317, by decide⟩,⟨61318, by decide⟩,⟨61319, by decide⟩,⟨61320, by decide⟩,⟨61321, by decide⟩,⟨61322, by decide⟩]
def part7 : List (Fin 77381) := [⟨61323, by decide⟩,⟨61324, by decide⟩,⟨61325, by decide⟩,⟨61326, by decide⟩,⟨61327, by decide⟩,⟨61328, by decide⟩,⟨61329, by decide⟩,⟨61330, by decide⟩,⟨61331, by decide⟩,⟨61332, by decide⟩,⟨61333, by decide⟩,⟨61334, by decide⟩,⟨61335, by decide⟩,⟨61336, by decide⟩,⟨61337, by decide⟩,⟨61338, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61211 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61211 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61211
