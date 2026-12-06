import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_57243`: IDs 57243 … 57370

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 57243 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_57243
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨57243, by decide⟩,⟨57244, by decide⟩,⟨57245, by decide⟩,⟨57246, by decide⟩,⟨57247, by decide⟩,⟨57248, by decide⟩,⟨57249, by decide⟩,⟨57250, by decide⟩,⟨57251, by decide⟩,⟨57252, by decide⟩,⟨57253, by decide⟩,⟨57254, by decide⟩,⟨57255, by decide⟩,⟨57256, by decide⟩,⟨57257, by decide⟩,⟨57258, by decide⟩]
def part1 : List (Fin 77381) := [⟨57259, by decide⟩,⟨57260, by decide⟩,⟨57261, by decide⟩,⟨57262, by decide⟩,⟨57263, by decide⟩,⟨57264, by decide⟩,⟨57265, by decide⟩,⟨57266, by decide⟩,⟨57267, by decide⟩,⟨57268, by decide⟩,⟨57269, by decide⟩,⟨57270, by decide⟩,⟨57271, by decide⟩,⟨57272, by decide⟩,⟨57273, by decide⟩,⟨57274, by decide⟩]
def part2 : List (Fin 77381) := [⟨57275, by decide⟩,⟨57276, by decide⟩,⟨57277, by decide⟩,⟨57278, by decide⟩,⟨57279, by decide⟩,⟨57280, by decide⟩,⟨57281, by decide⟩,⟨57282, by decide⟩,⟨57283, by decide⟩,⟨57284, by decide⟩,⟨57285, by decide⟩,⟨57286, by decide⟩,⟨57287, by decide⟩,⟨57288, by decide⟩,⟨57289, by decide⟩,⟨57290, by decide⟩]
def part3 : List (Fin 77381) := [⟨57291, by decide⟩,⟨57292, by decide⟩,⟨57293, by decide⟩,⟨57294, by decide⟩,⟨57295, by decide⟩,⟨57296, by decide⟩,⟨57297, by decide⟩,⟨57298, by decide⟩,⟨57299, by decide⟩,⟨57300, by decide⟩,⟨57301, by decide⟩,⟨57302, by decide⟩,⟨57303, by decide⟩,⟨57304, by decide⟩,⟨57305, by decide⟩,⟨57306, by decide⟩]
def part4 : List (Fin 77381) := [⟨57307, by decide⟩,⟨57308, by decide⟩,⟨57309, by decide⟩,⟨57310, by decide⟩,⟨57311, by decide⟩,⟨57312, by decide⟩,⟨57313, by decide⟩,⟨57314, by decide⟩,⟨57315, by decide⟩,⟨57316, by decide⟩,⟨57317, by decide⟩,⟨57318, by decide⟩,⟨57319, by decide⟩,⟨57320, by decide⟩,⟨57321, by decide⟩,⟨57322, by decide⟩]
def part5 : List (Fin 77381) := [⟨57323, by decide⟩,⟨57324, by decide⟩,⟨57325, by decide⟩,⟨57326, by decide⟩,⟨57327, by decide⟩,⟨57328, by decide⟩,⟨57329, by decide⟩,⟨57330, by decide⟩,⟨57331, by decide⟩,⟨57332, by decide⟩,⟨57333, by decide⟩,⟨57334, by decide⟩,⟨57335, by decide⟩,⟨57336, by decide⟩,⟨57337, by decide⟩,⟨57338, by decide⟩]
def part6 : List (Fin 77381) := [⟨57339, by decide⟩,⟨57340, by decide⟩,⟨57341, by decide⟩,⟨57342, by decide⟩,⟨57343, by decide⟩,⟨57344, by decide⟩,⟨57345, by decide⟩,⟨57346, by decide⟩,⟨57347, by decide⟩,⟨57348, by decide⟩,⟨57349, by decide⟩,⟨57350, by decide⟩,⟨57351, by decide⟩,⟨57352, by decide⟩,⟨57353, by decide⟩,⟨57354, by decide⟩]
def part7 : List (Fin 77381) := [⟨57355, by decide⟩,⟨57356, by decide⟩,⟨57357, by decide⟩,⟨57358, by decide⟩,⟨57359, by decide⟩,⟨57360, by decide⟩,⟨57361, by decide⟩,⟨57362, by decide⟩,⟨57363, by decide⟩,⟨57364, by decide⟩,⟨57365, by decide⟩,⟨57366, by decide⟩,⟨57367, by decide⟩,⟨57368, by decide⟩,⟨57369, by decide⟩,⟨57370, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 57243 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 57243 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_57243
