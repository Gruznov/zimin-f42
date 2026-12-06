import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_37217`: IDs 37217 … 37344

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37217 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_37217
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37217, by decide⟩,⟨37218, by decide⟩,⟨37219, by decide⟩,⟨37220, by decide⟩,⟨37221, by decide⟩,⟨37222, by decide⟩,⟨37223, by decide⟩,⟨37224, by decide⟩,⟨37225, by decide⟩,⟨37226, by decide⟩,⟨37227, by decide⟩,⟨37228, by decide⟩,⟨37229, by decide⟩,⟨37230, by decide⟩,⟨37231, by decide⟩,⟨37232, by decide⟩]
def part1 : List (Fin 77381) := [⟨37233, by decide⟩,⟨37234, by decide⟩,⟨37235, by decide⟩,⟨37236, by decide⟩,⟨37237, by decide⟩,⟨37238, by decide⟩,⟨37239, by decide⟩,⟨37240, by decide⟩,⟨37241, by decide⟩,⟨37242, by decide⟩,⟨37243, by decide⟩,⟨37244, by decide⟩,⟨37245, by decide⟩,⟨37246, by decide⟩,⟨37247, by decide⟩,⟨37248, by decide⟩]
def part2 : List (Fin 77381) := [⟨37249, by decide⟩,⟨37250, by decide⟩,⟨37251, by decide⟩,⟨37252, by decide⟩,⟨37253, by decide⟩,⟨37254, by decide⟩,⟨37255, by decide⟩,⟨37256, by decide⟩,⟨37257, by decide⟩,⟨37258, by decide⟩,⟨37259, by decide⟩,⟨37260, by decide⟩,⟨37261, by decide⟩,⟨37262, by decide⟩,⟨37263, by decide⟩,⟨37264, by decide⟩]
def part3 : List (Fin 77381) := [⟨37265, by decide⟩,⟨37266, by decide⟩,⟨37267, by decide⟩,⟨37268, by decide⟩,⟨37269, by decide⟩,⟨37270, by decide⟩,⟨37271, by decide⟩,⟨37272, by decide⟩,⟨37273, by decide⟩,⟨37274, by decide⟩,⟨37275, by decide⟩,⟨37276, by decide⟩,⟨37277, by decide⟩,⟨37278, by decide⟩,⟨37279, by decide⟩,⟨37280, by decide⟩]
def part4 : List (Fin 77381) := [⟨37281, by decide⟩,⟨37282, by decide⟩,⟨37283, by decide⟩,⟨37284, by decide⟩,⟨37285, by decide⟩,⟨37286, by decide⟩,⟨37287, by decide⟩,⟨37288, by decide⟩,⟨37289, by decide⟩,⟨37290, by decide⟩,⟨37291, by decide⟩,⟨37292, by decide⟩,⟨37293, by decide⟩,⟨37294, by decide⟩,⟨37295, by decide⟩,⟨37296, by decide⟩]
def part5 : List (Fin 77381) := [⟨37297, by decide⟩,⟨37298, by decide⟩,⟨37299, by decide⟩,⟨37300, by decide⟩,⟨37301, by decide⟩,⟨37302, by decide⟩,⟨37303, by decide⟩,⟨37304, by decide⟩,⟨37305, by decide⟩,⟨37306, by decide⟩,⟨37307, by decide⟩,⟨37308, by decide⟩,⟨37309, by decide⟩,⟨37310, by decide⟩,⟨37311, by decide⟩,⟨37312, by decide⟩]
def part6 : List (Fin 77381) := [⟨37313, by decide⟩,⟨37314, by decide⟩,⟨37315, by decide⟩,⟨37316, by decide⟩,⟨37317, by decide⟩,⟨37318, by decide⟩,⟨37319, by decide⟩,⟨37320, by decide⟩,⟨37321, by decide⟩,⟨37322, by decide⟩,⟨37323, by decide⟩,⟨37324, by decide⟩,⟨37325, by decide⟩,⟨37326, by decide⟩,⟨37327, by decide⟩,⟨37328, by decide⟩]
def part7 : List (Fin 77381) := [⟨37329, by decide⟩,⟨37330, by decide⟩,⟨37331, by decide⟩,⟨37332, by decide⟩,⟨37333, by decide⟩,⟨37334, by decide⟩,⟨37335, by decide⟩,⟨37336, by decide⟩,⟨37337, by decide⟩,⟨37338, by decide⟩,⟨37339, by decide⟩,⟨37340, by decide⟩,⟨37341, by decide⟩,⟨37342, by decide⟩,⟨37343, by decide⟩,⟨37344, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37217 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37217 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_37217
