import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19211`: IDs 19211 … 19338

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19211 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19211
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19211, by decide⟩,⟨19212, by decide⟩,⟨19213, by decide⟩,⟨19214, by decide⟩,⟨19215, by decide⟩,⟨19216, by decide⟩,⟨19217, by decide⟩,⟨19218, by decide⟩,⟨19219, by decide⟩,⟨19220, by decide⟩,⟨19221, by decide⟩,⟨19222, by decide⟩,⟨19223, by decide⟩,⟨19224, by decide⟩,⟨19225, by decide⟩,⟨19226, by decide⟩]
def part1 : List (Fin 77381) := [⟨19227, by decide⟩,⟨19228, by decide⟩,⟨19229, by decide⟩,⟨19230, by decide⟩,⟨19231, by decide⟩,⟨19232, by decide⟩,⟨19233, by decide⟩,⟨19234, by decide⟩,⟨19235, by decide⟩,⟨19236, by decide⟩,⟨19237, by decide⟩,⟨19238, by decide⟩,⟨19239, by decide⟩,⟨19240, by decide⟩,⟨19241, by decide⟩,⟨19242, by decide⟩]
def part2 : List (Fin 77381) := [⟨19243, by decide⟩,⟨19244, by decide⟩,⟨19245, by decide⟩,⟨19246, by decide⟩,⟨19247, by decide⟩,⟨19248, by decide⟩,⟨19249, by decide⟩,⟨19250, by decide⟩,⟨19251, by decide⟩,⟨19252, by decide⟩,⟨19253, by decide⟩,⟨19254, by decide⟩,⟨19255, by decide⟩,⟨19256, by decide⟩,⟨19257, by decide⟩,⟨19258, by decide⟩]
def part3 : List (Fin 77381) := [⟨19259, by decide⟩,⟨19260, by decide⟩,⟨19261, by decide⟩,⟨19262, by decide⟩,⟨19263, by decide⟩,⟨19264, by decide⟩,⟨19265, by decide⟩,⟨19266, by decide⟩,⟨19267, by decide⟩,⟨19268, by decide⟩,⟨19269, by decide⟩,⟨19270, by decide⟩,⟨19271, by decide⟩,⟨19272, by decide⟩,⟨19273, by decide⟩,⟨19274, by decide⟩]
def part4 : List (Fin 77381) := [⟨19275, by decide⟩,⟨19276, by decide⟩,⟨19277, by decide⟩,⟨19278, by decide⟩,⟨19279, by decide⟩,⟨19280, by decide⟩,⟨19281, by decide⟩,⟨19282, by decide⟩,⟨19283, by decide⟩,⟨19284, by decide⟩,⟨19285, by decide⟩,⟨19286, by decide⟩,⟨19287, by decide⟩,⟨19288, by decide⟩,⟨19289, by decide⟩,⟨19290, by decide⟩]
def part5 : List (Fin 77381) := [⟨19291, by decide⟩,⟨19292, by decide⟩,⟨19293, by decide⟩,⟨19294, by decide⟩,⟨19295, by decide⟩,⟨19296, by decide⟩,⟨19297, by decide⟩,⟨19298, by decide⟩,⟨19299, by decide⟩,⟨19300, by decide⟩,⟨19301, by decide⟩,⟨19302, by decide⟩,⟨19303, by decide⟩,⟨19304, by decide⟩,⟨19305, by decide⟩,⟨19306, by decide⟩]
def part6 : List (Fin 77381) := [⟨19307, by decide⟩,⟨19308, by decide⟩,⟨19309, by decide⟩,⟨19310, by decide⟩,⟨19311, by decide⟩,⟨19312, by decide⟩,⟨19313, by decide⟩,⟨19314, by decide⟩,⟨19315, by decide⟩,⟨19316, by decide⟩,⟨19317, by decide⟩,⟨19318, by decide⟩,⟨19319, by decide⟩,⟨19320, by decide⟩,⟨19321, by decide⟩,⟨19322, by decide⟩]
def part7 : List (Fin 77381) := [⟨19323, by decide⟩,⟨19324, by decide⟩,⟨19325, by decide⟩,⟨19326, by decide⟩,⟨19327, by decide⟩,⟨19328, by decide⟩,⟨19329, by decide⟩,⟨19330, by decide⟩,⟨19331, by decide⟩,⟨19332, by decide⟩,⟨19333, by decide⟩,⟨19334, by decide⟩,⟨19335, by decide⟩,⟨19336, by decide⟩,⟨19337, by decide⟩,⟨19338, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19211 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19211 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19211
