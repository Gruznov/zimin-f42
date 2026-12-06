import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42275`: IDs 42275 … 42402

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42275 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42275
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42275, by decide⟩,⟨42276, by decide⟩,⟨42277, by decide⟩,⟨42278, by decide⟩,⟨42279, by decide⟩,⟨42280, by decide⟩,⟨42281, by decide⟩,⟨42282, by decide⟩,⟨42283, by decide⟩,⟨42284, by decide⟩,⟨42285, by decide⟩,⟨42286, by decide⟩,⟨42287, by decide⟩,⟨42288, by decide⟩,⟨42289, by decide⟩,⟨42290, by decide⟩]
def part1 : List (Fin 77381) := [⟨42291, by decide⟩,⟨42292, by decide⟩,⟨42293, by decide⟩,⟨42294, by decide⟩,⟨42295, by decide⟩,⟨42296, by decide⟩,⟨42297, by decide⟩,⟨42298, by decide⟩,⟨42299, by decide⟩,⟨42300, by decide⟩,⟨42301, by decide⟩,⟨42302, by decide⟩,⟨42303, by decide⟩,⟨42304, by decide⟩,⟨42305, by decide⟩,⟨42306, by decide⟩]
def part2 : List (Fin 77381) := [⟨42307, by decide⟩,⟨42308, by decide⟩,⟨42309, by decide⟩,⟨42310, by decide⟩,⟨42311, by decide⟩,⟨42312, by decide⟩,⟨42313, by decide⟩,⟨42314, by decide⟩,⟨42315, by decide⟩,⟨42316, by decide⟩,⟨42317, by decide⟩,⟨42318, by decide⟩,⟨42319, by decide⟩,⟨42320, by decide⟩,⟨42321, by decide⟩,⟨42322, by decide⟩]
def part3 : List (Fin 77381) := [⟨42323, by decide⟩,⟨42324, by decide⟩,⟨42325, by decide⟩,⟨42326, by decide⟩,⟨42327, by decide⟩,⟨42328, by decide⟩,⟨42329, by decide⟩,⟨42330, by decide⟩,⟨42331, by decide⟩,⟨42332, by decide⟩,⟨42333, by decide⟩,⟨42334, by decide⟩,⟨42335, by decide⟩,⟨42336, by decide⟩,⟨42337, by decide⟩,⟨42338, by decide⟩]
def part4 : List (Fin 77381) := [⟨42339, by decide⟩,⟨42340, by decide⟩,⟨42341, by decide⟩,⟨42342, by decide⟩,⟨42343, by decide⟩,⟨42344, by decide⟩,⟨42345, by decide⟩,⟨42346, by decide⟩,⟨42347, by decide⟩,⟨42348, by decide⟩,⟨42349, by decide⟩,⟨42350, by decide⟩,⟨42351, by decide⟩,⟨42352, by decide⟩,⟨42353, by decide⟩,⟨42354, by decide⟩]
def part5 : List (Fin 77381) := [⟨42355, by decide⟩,⟨42356, by decide⟩,⟨42357, by decide⟩,⟨42358, by decide⟩,⟨42359, by decide⟩,⟨42360, by decide⟩,⟨42361, by decide⟩,⟨42362, by decide⟩,⟨42363, by decide⟩,⟨42364, by decide⟩,⟨42365, by decide⟩,⟨42366, by decide⟩,⟨42367, by decide⟩,⟨42368, by decide⟩,⟨42369, by decide⟩,⟨42370, by decide⟩]
def part6 : List (Fin 77381) := [⟨42371, by decide⟩,⟨42372, by decide⟩,⟨42373, by decide⟩,⟨42374, by decide⟩,⟨42375, by decide⟩,⟨42376, by decide⟩,⟨42377, by decide⟩,⟨42378, by decide⟩,⟨42379, by decide⟩,⟨42380, by decide⟩,⟨42381, by decide⟩,⟨42382, by decide⟩,⟨42383, by decide⟩,⟨42384, by decide⟩,⟨42385, by decide⟩,⟨42386, by decide⟩]
def part7 : List (Fin 77381) := [⟨42387, by decide⟩,⟨42388, by decide⟩,⟨42389, by decide⟩,⟨42390, by decide⟩,⟨42391, by decide⟩,⟨42392, by decide⟩,⟨42393, by decide⟩,⟨42394, by decide⟩,⟨42395, by decide⟩,⟨42396, by decide⟩,⟨42397, by decide⟩,⟨42398, by decide⟩,⟨42399, by decide⟩,⟨42400, by decide⟩,⟨42401, by decide⟩,⟨42402, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42275 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42275 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42275
