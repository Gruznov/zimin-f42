import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_21259`: IDs 21259 … 21352

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 21259 94`, proved in 6 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_21259
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨21259, by decide⟩,⟨21260, by decide⟩,⟨21261, by decide⟩,⟨21262, by decide⟩,⟨21263, by decide⟩,⟨21264, by decide⟩,⟨21265, by decide⟩,⟨21266, by decide⟩,⟨21267, by decide⟩,⟨21268, by decide⟩,⟨21269, by decide⟩,⟨21270, by decide⟩,⟨21271, by decide⟩,⟨21272, by decide⟩,⟨21273, by decide⟩,⟨21274, by decide⟩]
def part1 : List (Fin 77381) := [⟨21275, by decide⟩,⟨21276, by decide⟩,⟨21277, by decide⟩,⟨21278, by decide⟩,⟨21279, by decide⟩,⟨21280, by decide⟩,⟨21281, by decide⟩,⟨21282, by decide⟩,⟨21283, by decide⟩,⟨21284, by decide⟩,⟨21285, by decide⟩,⟨21286, by decide⟩,⟨21287, by decide⟩,⟨21288, by decide⟩,⟨21289, by decide⟩,⟨21290, by decide⟩]
def part2 : List (Fin 77381) := [⟨21291, by decide⟩,⟨21292, by decide⟩,⟨21293, by decide⟩,⟨21294, by decide⟩,⟨21295, by decide⟩,⟨21296, by decide⟩,⟨21297, by decide⟩,⟨21298, by decide⟩,⟨21299, by decide⟩,⟨21300, by decide⟩,⟨21301, by decide⟩,⟨21302, by decide⟩,⟨21303, by decide⟩,⟨21304, by decide⟩,⟨21305, by decide⟩,⟨21306, by decide⟩]
def part3 : List (Fin 77381) := [⟨21307, by decide⟩,⟨21308, by decide⟩,⟨21309, by decide⟩,⟨21310, by decide⟩,⟨21311, by decide⟩,⟨21312, by decide⟩,⟨21313, by decide⟩,⟨21314, by decide⟩,⟨21315, by decide⟩,⟨21316, by decide⟩,⟨21317, by decide⟩,⟨21318, by decide⟩,⟨21319, by decide⟩,⟨21320, by decide⟩,⟨21321, by decide⟩,⟨21322, by decide⟩]
def part4 : List (Fin 77381) := [⟨21323, by decide⟩,⟨21324, by decide⟩,⟨21325, by decide⟩,⟨21326, by decide⟩,⟨21327, by decide⟩,⟨21328, by decide⟩,⟨21329, by decide⟩,⟨21330, by decide⟩,⟨21331, by decide⟩,⟨21332, by decide⟩,⟨21333, by decide⟩,⟨21334, by decide⟩,⟨21335, by decide⟩,⟨21336, by decide⟩,⟨21337, by decide⟩,⟨21338, by decide⟩]
def part5 : List (Fin 77381) := [⟨21339, by decide⟩,⟨21340, by decide⟩,⟨21341, by decide⟩,⟨21342, by decide⟩,⟨21343, by decide⟩,⟨21344, by decide⟩,⟨21345, by decide⟩,⟨21346, by decide⟩,⟨21347, by decide⟩,⟨21348, by decide⟩,⟨21349, by decide⟩,⟨21350, by decide⟩,⟨21351, by decide⟩,⟨21352, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([]))))))
theorem parts_exact : allParts = blockIds 21259 94 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 21259 94) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([]))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ ([])))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ ([]))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ ([])))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ ([]))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 ([])).mpr ⟨part5_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_21259
