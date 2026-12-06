import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_54227`: IDs 54227 … 54354

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 54227 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_54227
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨54227, by decide⟩,⟨54228, by decide⟩,⟨54229, by decide⟩,⟨54230, by decide⟩,⟨54231, by decide⟩,⟨54232, by decide⟩,⟨54233, by decide⟩,⟨54234, by decide⟩,⟨54235, by decide⟩,⟨54236, by decide⟩,⟨54237, by decide⟩,⟨54238, by decide⟩,⟨54239, by decide⟩,⟨54240, by decide⟩,⟨54241, by decide⟩,⟨54242, by decide⟩]
def part1 : List (Fin 77381) := [⟨54243, by decide⟩,⟨54244, by decide⟩,⟨54245, by decide⟩,⟨54246, by decide⟩,⟨54247, by decide⟩,⟨54248, by decide⟩,⟨54249, by decide⟩,⟨54250, by decide⟩,⟨54251, by decide⟩,⟨54252, by decide⟩,⟨54253, by decide⟩,⟨54254, by decide⟩,⟨54255, by decide⟩,⟨54256, by decide⟩,⟨54257, by decide⟩,⟨54258, by decide⟩]
def part2 : List (Fin 77381) := [⟨54259, by decide⟩,⟨54260, by decide⟩,⟨54261, by decide⟩,⟨54262, by decide⟩,⟨54263, by decide⟩,⟨54264, by decide⟩,⟨54265, by decide⟩,⟨54266, by decide⟩,⟨54267, by decide⟩,⟨54268, by decide⟩,⟨54269, by decide⟩,⟨54270, by decide⟩,⟨54271, by decide⟩,⟨54272, by decide⟩,⟨54273, by decide⟩,⟨54274, by decide⟩]
def part3 : List (Fin 77381) := [⟨54275, by decide⟩,⟨54276, by decide⟩,⟨54277, by decide⟩,⟨54278, by decide⟩,⟨54279, by decide⟩,⟨54280, by decide⟩,⟨54281, by decide⟩,⟨54282, by decide⟩,⟨54283, by decide⟩,⟨54284, by decide⟩,⟨54285, by decide⟩,⟨54286, by decide⟩,⟨54287, by decide⟩,⟨54288, by decide⟩,⟨54289, by decide⟩,⟨54290, by decide⟩]
def part4 : List (Fin 77381) := [⟨54291, by decide⟩,⟨54292, by decide⟩,⟨54293, by decide⟩,⟨54294, by decide⟩,⟨54295, by decide⟩,⟨54296, by decide⟩,⟨54297, by decide⟩,⟨54298, by decide⟩,⟨54299, by decide⟩,⟨54300, by decide⟩,⟨54301, by decide⟩,⟨54302, by decide⟩,⟨54303, by decide⟩,⟨54304, by decide⟩,⟨54305, by decide⟩,⟨54306, by decide⟩]
def part5 : List (Fin 77381) := [⟨54307, by decide⟩,⟨54308, by decide⟩,⟨54309, by decide⟩,⟨54310, by decide⟩,⟨54311, by decide⟩,⟨54312, by decide⟩,⟨54313, by decide⟩,⟨54314, by decide⟩,⟨54315, by decide⟩,⟨54316, by decide⟩,⟨54317, by decide⟩,⟨54318, by decide⟩,⟨54319, by decide⟩,⟨54320, by decide⟩,⟨54321, by decide⟩,⟨54322, by decide⟩]
def part6 : List (Fin 77381) := [⟨54323, by decide⟩,⟨54324, by decide⟩,⟨54325, by decide⟩,⟨54326, by decide⟩,⟨54327, by decide⟩,⟨54328, by decide⟩,⟨54329, by decide⟩,⟨54330, by decide⟩,⟨54331, by decide⟩,⟨54332, by decide⟩,⟨54333, by decide⟩,⟨54334, by decide⟩,⟨54335, by decide⟩,⟨54336, by decide⟩,⟨54337, by decide⟩,⟨54338, by decide⟩]
def part7 : List (Fin 77381) := [⟨54339, by decide⟩,⟨54340, by decide⟩,⟨54341, by decide⟩,⟨54342, by decide⟩,⟨54343, by decide⟩,⟨54344, by decide⟩,⟨54345, by decide⟩,⟨54346, by decide⟩,⟨54347, by decide⟩,⟨54348, by decide⟩,⟨54349, by decide⟩,⟨54350, by decide⟩,⟨54351, by decide⟩,⟨54352, by decide⟩,⟨54353, by decide⟩,⟨54354, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 54227 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 54227 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_54227
