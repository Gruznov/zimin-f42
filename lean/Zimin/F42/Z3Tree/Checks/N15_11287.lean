import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11287`: IDs 11287 … 11414

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11287 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11287
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11287, by decide⟩,⟨11288, by decide⟩,⟨11289, by decide⟩,⟨11290, by decide⟩,⟨11291, by decide⟩,⟨11292, by decide⟩,⟨11293, by decide⟩,⟨11294, by decide⟩,⟨11295, by decide⟩,⟨11296, by decide⟩,⟨11297, by decide⟩,⟨11298, by decide⟩,⟨11299, by decide⟩,⟨11300, by decide⟩,⟨11301, by decide⟩,⟨11302, by decide⟩]
def part1 : List (Fin 77381) := [⟨11303, by decide⟩,⟨11304, by decide⟩,⟨11305, by decide⟩,⟨11306, by decide⟩,⟨11307, by decide⟩,⟨11308, by decide⟩,⟨11309, by decide⟩,⟨11310, by decide⟩,⟨11311, by decide⟩,⟨11312, by decide⟩,⟨11313, by decide⟩,⟨11314, by decide⟩,⟨11315, by decide⟩,⟨11316, by decide⟩,⟨11317, by decide⟩,⟨11318, by decide⟩]
def part2 : List (Fin 77381) := [⟨11319, by decide⟩,⟨11320, by decide⟩,⟨11321, by decide⟩,⟨11322, by decide⟩,⟨11323, by decide⟩,⟨11324, by decide⟩,⟨11325, by decide⟩,⟨11326, by decide⟩,⟨11327, by decide⟩,⟨11328, by decide⟩,⟨11329, by decide⟩,⟨11330, by decide⟩,⟨11331, by decide⟩,⟨11332, by decide⟩,⟨11333, by decide⟩,⟨11334, by decide⟩]
def part3 : List (Fin 77381) := [⟨11335, by decide⟩,⟨11336, by decide⟩,⟨11337, by decide⟩,⟨11338, by decide⟩,⟨11339, by decide⟩,⟨11340, by decide⟩,⟨11341, by decide⟩,⟨11342, by decide⟩,⟨11343, by decide⟩,⟨11344, by decide⟩,⟨11345, by decide⟩,⟨11346, by decide⟩,⟨11347, by decide⟩,⟨11348, by decide⟩,⟨11349, by decide⟩,⟨11350, by decide⟩]
def part4 : List (Fin 77381) := [⟨11351, by decide⟩,⟨11352, by decide⟩,⟨11353, by decide⟩,⟨11354, by decide⟩,⟨11355, by decide⟩,⟨11356, by decide⟩,⟨11357, by decide⟩,⟨11358, by decide⟩,⟨11359, by decide⟩,⟨11360, by decide⟩,⟨11361, by decide⟩,⟨11362, by decide⟩,⟨11363, by decide⟩,⟨11364, by decide⟩,⟨11365, by decide⟩,⟨11366, by decide⟩]
def part5 : List (Fin 77381) := [⟨11367, by decide⟩,⟨11368, by decide⟩,⟨11369, by decide⟩,⟨11370, by decide⟩,⟨11371, by decide⟩,⟨11372, by decide⟩,⟨11373, by decide⟩,⟨11374, by decide⟩,⟨11375, by decide⟩,⟨11376, by decide⟩,⟨11377, by decide⟩,⟨11378, by decide⟩,⟨11379, by decide⟩,⟨11380, by decide⟩,⟨11381, by decide⟩,⟨11382, by decide⟩]
def part6 : List (Fin 77381) := [⟨11383, by decide⟩,⟨11384, by decide⟩,⟨11385, by decide⟩,⟨11386, by decide⟩,⟨11387, by decide⟩,⟨11388, by decide⟩,⟨11389, by decide⟩,⟨11390, by decide⟩,⟨11391, by decide⟩,⟨11392, by decide⟩,⟨11393, by decide⟩,⟨11394, by decide⟩,⟨11395, by decide⟩,⟨11396, by decide⟩,⟨11397, by decide⟩,⟨11398, by decide⟩]
def part7 : List (Fin 77381) := [⟨11399, by decide⟩,⟨11400, by decide⟩,⟨11401, by decide⟩,⟨11402, by decide⟩,⟨11403, by decide⟩,⟨11404, by decide⟩,⟨11405, by decide⟩,⟨11406, by decide⟩,⟨11407, by decide⟩,⟨11408, by decide⟩,⟨11409, by decide⟩,⟨11410, by decide⟩,⟨11411, by decide⟩,⟨11412, by decide⟩,⟨11413, by decide⟩,⟨11414, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11287 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11287 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11287
