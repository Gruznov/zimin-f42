import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_33249`: IDs 33249 … 33376

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 33249 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_33249
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨33249, by decide⟩,⟨33250, by decide⟩,⟨33251, by decide⟩,⟨33252, by decide⟩,⟨33253, by decide⟩,⟨33254, by decide⟩,⟨33255, by decide⟩,⟨33256, by decide⟩,⟨33257, by decide⟩,⟨33258, by decide⟩,⟨33259, by decide⟩,⟨33260, by decide⟩,⟨33261, by decide⟩,⟨33262, by decide⟩,⟨33263, by decide⟩,⟨33264, by decide⟩]
def part1 : List (Fin 77381) := [⟨33265, by decide⟩,⟨33266, by decide⟩,⟨33267, by decide⟩,⟨33268, by decide⟩,⟨33269, by decide⟩,⟨33270, by decide⟩,⟨33271, by decide⟩,⟨33272, by decide⟩,⟨33273, by decide⟩,⟨33274, by decide⟩,⟨33275, by decide⟩,⟨33276, by decide⟩,⟨33277, by decide⟩,⟨33278, by decide⟩,⟨33279, by decide⟩,⟨33280, by decide⟩]
def part2 : List (Fin 77381) := [⟨33281, by decide⟩,⟨33282, by decide⟩,⟨33283, by decide⟩,⟨33284, by decide⟩,⟨33285, by decide⟩,⟨33286, by decide⟩,⟨33287, by decide⟩,⟨33288, by decide⟩,⟨33289, by decide⟩,⟨33290, by decide⟩,⟨33291, by decide⟩,⟨33292, by decide⟩,⟨33293, by decide⟩,⟨33294, by decide⟩,⟨33295, by decide⟩,⟨33296, by decide⟩]
def part3 : List (Fin 77381) := [⟨33297, by decide⟩,⟨33298, by decide⟩,⟨33299, by decide⟩,⟨33300, by decide⟩,⟨33301, by decide⟩,⟨33302, by decide⟩,⟨33303, by decide⟩,⟨33304, by decide⟩,⟨33305, by decide⟩,⟨33306, by decide⟩,⟨33307, by decide⟩,⟨33308, by decide⟩,⟨33309, by decide⟩,⟨33310, by decide⟩,⟨33311, by decide⟩,⟨33312, by decide⟩]
def part4 : List (Fin 77381) := [⟨33313, by decide⟩,⟨33314, by decide⟩,⟨33315, by decide⟩,⟨33316, by decide⟩,⟨33317, by decide⟩,⟨33318, by decide⟩,⟨33319, by decide⟩,⟨33320, by decide⟩,⟨33321, by decide⟩,⟨33322, by decide⟩,⟨33323, by decide⟩,⟨33324, by decide⟩,⟨33325, by decide⟩,⟨33326, by decide⟩,⟨33327, by decide⟩,⟨33328, by decide⟩]
def part5 : List (Fin 77381) := [⟨33329, by decide⟩,⟨33330, by decide⟩,⟨33331, by decide⟩,⟨33332, by decide⟩,⟨33333, by decide⟩,⟨33334, by decide⟩,⟨33335, by decide⟩,⟨33336, by decide⟩,⟨33337, by decide⟩,⟨33338, by decide⟩,⟨33339, by decide⟩,⟨33340, by decide⟩,⟨33341, by decide⟩,⟨33342, by decide⟩,⟨33343, by decide⟩,⟨33344, by decide⟩]
def part6 : List (Fin 77381) := [⟨33345, by decide⟩,⟨33346, by decide⟩,⟨33347, by decide⟩,⟨33348, by decide⟩,⟨33349, by decide⟩,⟨33350, by decide⟩,⟨33351, by decide⟩,⟨33352, by decide⟩,⟨33353, by decide⟩,⟨33354, by decide⟩,⟨33355, by decide⟩,⟨33356, by decide⟩,⟨33357, by decide⟩,⟨33358, by decide⟩,⟨33359, by decide⟩,⟨33360, by decide⟩]
def part7 : List (Fin 77381) := [⟨33361, by decide⟩,⟨33362, by decide⟩,⟨33363, by decide⟩,⟨33364, by decide⟩,⟨33365, by decide⟩,⟨33366, by decide⟩,⟨33367, by decide⟩,⟨33368, by decide⟩,⟨33369, by decide⟩,⟨33370, by decide⟩,⟨33371, by decide⟩,⟨33372, by decide⟩,⟨33373, by decide⟩,⟨33374, by decide⟩,⟨33375, by decide⟩,⟨33376, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 33249 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 33249 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_33249
