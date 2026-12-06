import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_50259`: IDs 50259 … 50386

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 50259 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_50259
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨50259, by decide⟩,⟨50260, by decide⟩,⟨50261, by decide⟩,⟨50262, by decide⟩,⟨50263, by decide⟩,⟨50264, by decide⟩,⟨50265, by decide⟩,⟨50266, by decide⟩,⟨50267, by decide⟩,⟨50268, by decide⟩,⟨50269, by decide⟩,⟨50270, by decide⟩,⟨50271, by decide⟩,⟨50272, by decide⟩,⟨50273, by decide⟩,⟨50274, by decide⟩]
def part1 : List (Fin 77381) := [⟨50275, by decide⟩,⟨50276, by decide⟩,⟨50277, by decide⟩,⟨50278, by decide⟩,⟨50279, by decide⟩,⟨50280, by decide⟩,⟨50281, by decide⟩,⟨50282, by decide⟩,⟨50283, by decide⟩,⟨50284, by decide⟩,⟨50285, by decide⟩,⟨50286, by decide⟩,⟨50287, by decide⟩,⟨50288, by decide⟩,⟨50289, by decide⟩,⟨50290, by decide⟩]
def part2 : List (Fin 77381) := [⟨50291, by decide⟩,⟨50292, by decide⟩,⟨50293, by decide⟩,⟨50294, by decide⟩,⟨50295, by decide⟩,⟨50296, by decide⟩,⟨50297, by decide⟩,⟨50298, by decide⟩,⟨50299, by decide⟩,⟨50300, by decide⟩,⟨50301, by decide⟩,⟨50302, by decide⟩,⟨50303, by decide⟩,⟨50304, by decide⟩,⟨50305, by decide⟩,⟨50306, by decide⟩]
def part3 : List (Fin 77381) := [⟨50307, by decide⟩,⟨50308, by decide⟩,⟨50309, by decide⟩,⟨50310, by decide⟩,⟨50311, by decide⟩,⟨50312, by decide⟩,⟨50313, by decide⟩,⟨50314, by decide⟩,⟨50315, by decide⟩,⟨50316, by decide⟩,⟨50317, by decide⟩,⟨50318, by decide⟩,⟨50319, by decide⟩,⟨50320, by decide⟩,⟨50321, by decide⟩,⟨50322, by decide⟩]
def part4 : List (Fin 77381) := [⟨50323, by decide⟩,⟨50324, by decide⟩,⟨50325, by decide⟩,⟨50326, by decide⟩,⟨50327, by decide⟩,⟨50328, by decide⟩,⟨50329, by decide⟩,⟨50330, by decide⟩,⟨50331, by decide⟩,⟨50332, by decide⟩,⟨50333, by decide⟩,⟨50334, by decide⟩,⟨50335, by decide⟩,⟨50336, by decide⟩,⟨50337, by decide⟩,⟨50338, by decide⟩]
def part5 : List (Fin 77381) := [⟨50339, by decide⟩,⟨50340, by decide⟩,⟨50341, by decide⟩,⟨50342, by decide⟩,⟨50343, by decide⟩,⟨50344, by decide⟩,⟨50345, by decide⟩,⟨50346, by decide⟩,⟨50347, by decide⟩,⟨50348, by decide⟩,⟨50349, by decide⟩,⟨50350, by decide⟩,⟨50351, by decide⟩,⟨50352, by decide⟩,⟨50353, by decide⟩,⟨50354, by decide⟩]
def part6 : List (Fin 77381) := [⟨50355, by decide⟩,⟨50356, by decide⟩,⟨50357, by decide⟩,⟨50358, by decide⟩,⟨50359, by decide⟩,⟨50360, by decide⟩,⟨50361, by decide⟩,⟨50362, by decide⟩,⟨50363, by decide⟩,⟨50364, by decide⟩,⟨50365, by decide⟩,⟨50366, by decide⟩,⟨50367, by decide⟩,⟨50368, by decide⟩,⟨50369, by decide⟩,⟨50370, by decide⟩]
def part7 : List (Fin 77381) := [⟨50371, by decide⟩,⟨50372, by decide⟩,⟨50373, by decide⟩,⟨50374, by decide⟩,⟨50375, by decide⟩,⟨50376, by decide⟩,⟨50377, by decide⟩,⟨50378, by decide⟩,⟨50379, by decide⟩,⟨50380, by decide⟩,⟨50381, by decide⟩,⟨50382, by decide⟩,⟨50383, by decide⟩,⟨50384, by decide⟩,⟨50385, by decide⟩,⟨50386, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 50259 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 50259 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_50259
