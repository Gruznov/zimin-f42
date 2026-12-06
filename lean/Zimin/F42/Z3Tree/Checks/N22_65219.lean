import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65219`: IDs 65219 … 65346

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65219 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65219
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65219, by decide⟩,⟨65220, by decide⟩,⟨65221, by decide⟩,⟨65222, by decide⟩,⟨65223, by decide⟩,⟨65224, by decide⟩,⟨65225, by decide⟩,⟨65226, by decide⟩,⟨65227, by decide⟩,⟨65228, by decide⟩,⟨65229, by decide⟩,⟨65230, by decide⟩,⟨65231, by decide⟩,⟨65232, by decide⟩,⟨65233, by decide⟩,⟨65234, by decide⟩]
def part1 : List (Fin 77381) := [⟨65235, by decide⟩,⟨65236, by decide⟩,⟨65237, by decide⟩,⟨65238, by decide⟩,⟨65239, by decide⟩,⟨65240, by decide⟩,⟨65241, by decide⟩,⟨65242, by decide⟩,⟨65243, by decide⟩,⟨65244, by decide⟩,⟨65245, by decide⟩,⟨65246, by decide⟩,⟨65247, by decide⟩,⟨65248, by decide⟩,⟨65249, by decide⟩,⟨65250, by decide⟩]
def part2 : List (Fin 77381) := [⟨65251, by decide⟩,⟨65252, by decide⟩,⟨65253, by decide⟩,⟨65254, by decide⟩,⟨65255, by decide⟩,⟨65256, by decide⟩,⟨65257, by decide⟩,⟨65258, by decide⟩,⟨65259, by decide⟩,⟨65260, by decide⟩,⟨65261, by decide⟩,⟨65262, by decide⟩,⟨65263, by decide⟩,⟨65264, by decide⟩,⟨65265, by decide⟩,⟨65266, by decide⟩]
def part3 : List (Fin 77381) := [⟨65267, by decide⟩,⟨65268, by decide⟩,⟨65269, by decide⟩,⟨65270, by decide⟩,⟨65271, by decide⟩,⟨65272, by decide⟩,⟨65273, by decide⟩,⟨65274, by decide⟩,⟨65275, by decide⟩,⟨65276, by decide⟩,⟨65277, by decide⟩,⟨65278, by decide⟩,⟨65279, by decide⟩,⟨65280, by decide⟩,⟨65281, by decide⟩,⟨65282, by decide⟩]
def part4 : List (Fin 77381) := [⟨65283, by decide⟩,⟨65284, by decide⟩,⟨65285, by decide⟩,⟨65286, by decide⟩,⟨65287, by decide⟩,⟨65288, by decide⟩,⟨65289, by decide⟩,⟨65290, by decide⟩,⟨65291, by decide⟩,⟨65292, by decide⟩,⟨65293, by decide⟩,⟨65294, by decide⟩,⟨65295, by decide⟩,⟨65296, by decide⟩,⟨65297, by decide⟩,⟨65298, by decide⟩]
def part5 : List (Fin 77381) := [⟨65299, by decide⟩,⟨65300, by decide⟩,⟨65301, by decide⟩,⟨65302, by decide⟩,⟨65303, by decide⟩,⟨65304, by decide⟩,⟨65305, by decide⟩,⟨65306, by decide⟩,⟨65307, by decide⟩,⟨65308, by decide⟩,⟨65309, by decide⟩,⟨65310, by decide⟩,⟨65311, by decide⟩,⟨65312, by decide⟩,⟨65313, by decide⟩,⟨65314, by decide⟩]
def part6 : List (Fin 77381) := [⟨65315, by decide⟩,⟨65316, by decide⟩,⟨65317, by decide⟩,⟨65318, by decide⟩,⟨65319, by decide⟩,⟨65320, by decide⟩,⟨65321, by decide⟩,⟨65322, by decide⟩,⟨65323, by decide⟩,⟨65324, by decide⟩,⟨65325, by decide⟩,⟨65326, by decide⟩,⟨65327, by decide⟩,⟨65328, by decide⟩,⟨65329, by decide⟩,⟨65330, by decide⟩]
def part7 : List (Fin 77381) := [⟨65331, by decide⟩,⟨65332, by decide⟩,⟨65333, by decide⟩,⟨65334, by decide⟩,⟨65335, by decide⟩,⟨65336, by decide⟩,⟨65337, by decide⟩,⟨65338, by decide⟩,⟨65339, by decide⟩,⟨65340, by decide⟩,⟨65341, by decide⟩,⟨65342, by decide⟩,⟨65343, by decide⟩,⟨65344, by decide⟩,⟨65345, by decide⟩,⟨65346, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65219 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65219 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65219
