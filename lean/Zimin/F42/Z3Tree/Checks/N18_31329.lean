import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_31329`: IDs 31329 … 31456

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 31329 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_31329
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨31329, by decide⟩,⟨31330, by decide⟩,⟨31331, by decide⟩,⟨31332, by decide⟩,⟨31333, by decide⟩,⟨31334, by decide⟩,⟨31335, by decide⟩,⟨31336, by decide⟩,⟨31337, by decide⟩,⟨31338, by decide⟩,⟨31339, by decide⟩,⟨31340, by decide⟩,⟨31341, by decide⟩,⟨31342, by decide⟩,⟨31343, by decide⟩,⟨31344, by decide⟩]
def part1 : List (Fin 77381) := [⟨31345, by decide⟩,⟨31346, by decide⟩,⟨31347, by decide⟩,⟨31348, by decide⟩,⟨31349, by decide⟩,⟨31350, by decide⟩,⟨31351, by decide⟩,⟨31352, by decide⟩,⟨31353, by decide⟩,⟨31354, by decide⟩,⟨31355, by decide⟩,⟨31356, by decide⟩,⟨31357, by decide⟩,⟨31358, by decide⟩,⟨31359, by decide⟩,⟨31360, by decide⟩]
def part2 : List (Fin 77381) := [⟨31361, by decide⟩,⟨31362, by decide⟩,⟨31363, by decide⟩,⟨31364, by decide⟩,⟨31365, by decide⟩,⟨31366, by decide⟩,⟨31367, by decide⟩,⟨31368, by decide⟩,⟨31369, by decide⟩,⟨31370, by decide⟩,⟨31371, by decide⟩,⟨31372, by decide⟩,⟨31373, by decide⟩,⟨31374, by decide⟩,⟨31375, by decide⟩,⟨31376, by decide⟩]
def part3 : List (Fin 77381) := [⟨31377, by decide⟩,⟨31378, by decide⟩,⟨31379, by decide⟩,⟨31380, by decide⟩,⟨31381, by decide⟩,⟨31382, by decide⟩,⟨31383, by decide⟩,⟨31384, by decide⟩,⟨31385, by decide⟩,⟨31386, by decide⟩,⟨31387, by decide⟩,⟨31388, by decide⟩,⟨31389, by decide⟩,⟨31390, by decide⟩,⟨31391, by decide⟩,⟨31392, by decide⟩]
def part4 : List (Fin 77381) := [⟨31393, by decide⟩,⟨31394, by decide⟩,⟨31395, by decide⟩,⟨31396, by decide⟩,⟨31397, by decide⟩,⟨31398, by decide⟩,⟨31399, by decide⟩,⟨31400, by decide⟩,⟨31401, by decide⟩,⟨31402, by decide⟩,⟨31403, by decide⟩,⟨31404, by decide⟩,⟨31405, by decide⟩,⟨31406, by decide⟩,⟨31407, by decide⟩,⟨31408, by decide⟩]
def part5 : List (Fin 77381) := [⟨31409, by decide⟩,⟨31410, by decide⟩,⟨31411, by decide⟩,⟨31412, by decide⟩,⟨31413, by decide⟩,⟨31414, by decide⟩,⟨31415, by decide⟩,⟨31416, by decide⟩,⟨31417, by decide⟩,⟨31418, by decide⟩,⟨31419, by decide⟩,⟨31420, by decide⟩,⟨31421, by decide⟩,⟨31422, by decide⟩,⟨31423, by decide⟩,⟨31424, by decide⟩]
def part6 : List (Fin 77381) := [⟨31425, by decide⟩,⟨31426, by decide⟩,⟨31427, by decide⟩,⟨31428, by decide⟩,⟨31429, by decide⟩,⟨31430, by decide⟩,⟨31431, by decide⟩,⟨31432, by decide⟩,⟨31433, by decide⟩,⟨31434, by decide⟩,⟨31435, by decide⟩,⟨31436, by decide⟩,⟨31437, by decide⟩,⟨31438, by decide⟩,⟨31439, by decide⟩,⟨31440, by decide⟩]
def part7 : List (Fin 77381) := [⟨31441, by decide⟩,⟨31442, by decide⟩,⟨31443, by decide⟩,⟨31444, by decide⟩,⟨31445, by decide⟩,⟨31446, by decide⟩,⟨31447, by decide⟩,⟨31448, by decide⟩,⟨31449, by decide⟩,⟨31450, by decide⟩,⟨31451, by decide⟩,⟨31452, by decide⟩,⟨31453, by decide⟩,⟨31454, by decide⟩,⟨31455, by decide⟩,⟨31456, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 31329 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 31329 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_31329
