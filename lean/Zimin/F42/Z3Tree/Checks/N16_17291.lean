import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_17291`: IDs 17291 … 17418

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 17291 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_17291
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨17291, by decide⟩,⟨17292, by decide⟩,⟨17293, by decide⟩,⟨17294, by decide⟩,⟨17295, by decide⟩,⟨17296, by decide⟩,⟨17297, by decide⟩,⟨17298, by decide⟩,⟨17299, by decide⟩,⟨17300, by decide⟩,⟨17301, by decide⟩,⟨17302, by decide⟩,⟨17303, by decide⟩,⟨17304, by decide⟩,⟨17305, by decide⟩,⟨17306, by decide⟩]
def part1 : List (Fin 77381) := [⟨17307, by decide⟩,⟨17308, by decide⟩,⟨17309, by decide⟩,⟨17310, by decide⟩,⟨17311, by decide⟩,⟨17312, by decide⟩,⟨17313, by decide⟩,⟨17314, by decide⟩,⟨17315, by decide⟩,⟨17316, by decide⟩,⟨17317, by decide⟩,⟨17318, by decide⟩,⟨17319, by decide⟩,⟨17320, by decide⟩,⟨17321, by decide⟩,⟨17322, by decide⟩]
def part2 : List (Fin 77381) := [⟨17323, by decide⟩,⟨17324, by decide⟩,⟨17325, by decide⟩,⟨17326, by decide⟩,⟨17327, by decide⟩,⟨17328, by decide⟩,⟨17329, by decide⟩,⟨17330, by decide⟩,⟨17331, by decide⟩,⟨17332, by decide⟩,⟨17333, by decide⟩,⟨17334, by decide⟩,⟨17335, by decide⟩,⟨17336, by decide⟩,⟨17337, by decide⟩,⟨17338, by decide⟩]
def part3 : List (Fin 77381) := [⟨17339, by decide⟩,⟨17340, by decide⟩,⟨17341, by decide⟩,⟨17342, by decide⟩,⟨17343, by decide⟩,⟨17344, by decide⟩,⟨17345, by decide⟩,⟨17346, by decide⟩,⟨17347, by decide⟩,⟨17348, by decide⟩,⟨17349, by decide⟩,⟨17350, by decide⟩,⟨17351, by decide⟩,⟨17352, by decide⟩,⟨17353, by decide⟩,⟨17354, by decide⟩]
def part4 : List (Fin 77381) := [⟨17355, by decide⟩,⟨17356, by decide⟩,⟨17357, by decide⟩,⟨17358, by decide⟩,⟨17359, by decide⟩,⟨17360, by decide⟩,⟨17361, by decide⟩,⟨17362, by decide⟩,⟨17363, by decide⟩,⟨17364, by decide⟩,⟨17365, by decide⟩,⟨17366, by decide⟩,⟨17367, by decide⟩,⟨17368, by decide⟩,⟨17369, by decide⟩,⟨17370, by decide⟩]
def part5 : List (Fin 77381) := [⟨17371, by decide⟩,⟨17372, by decide⟩,⟨17373, by decide⟩,⟨17374, by decide⟩,⟨17375, by decide⟩,⟨17376, by decide⟩,⟨17377, by decide⟩,⟨17378, by decide⟩,⟨17379, by decide⟩,⟨17380, by decide⟩,⟨17381, by decide⟩,⟨17382, by decide⟩,⟨17383, by decide⟩,⟨17384, by decide⟩,⟨17385, by decide⟩,⟨17386, by decide⟩]
def part6 : List (Fin 77381) := [⟨17387, by decide⟩,⟨17388, by decide⟩,⟨17389, by decide⟩,⟨17390, by decide⟩,⟨17391, by decide⟩,⟨17392, by decide⟩,⟨17393, by decide⟩,⟨17394, by decide⟩,⟨17395, by decide⟩,⟨17396, by decide⟩,⟨17397, by decide⟩,⟨17398, by decide⟩,⟨17399, by decide⟩,⟨17400, by decide⟩,⟨17401, by decide⟩,⟨17402, by decide⟩]
def part7 : List (Fin 77381) := [⟨17403, by decide⟩,⟨17404, by decide⟩,⟨17405, by decide⟩,⟨17406, by decide⟩,⟨17407, by decide⟩,⟨17408, by decide⟩,⟨17409, by decide⟩,⟨17410, by decide⟩,⟨17411, by decide⟩,⟨17412, by decide⟩,⟨17413, by decide⟩,⟨17414, by decide⟩,⟨17415, by decide⟩,⟨17416, by decide⟩,⟨17417, by decide⟩,⟨17418, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 17291 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 17291 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_17291
