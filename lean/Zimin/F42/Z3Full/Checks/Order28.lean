import Zimin.F42.Z3Full.Rows303

/-!
# Z3Full — check module `Order28`: IDs 77333 … 77380

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 77333 48`, proved in 3 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Order28
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [77333, 77334, 77335, 77336, 77337, 77338, 77339, 77340, 77341, 77342, 77343, 77344, 77345, 77346, 77347, 77348]
def part1 : List ℕ := [77349, 77350, 77351, 77352, 77353, 77354, 77355, 77356, 77357, 77358, 77359, 77360, 77361, 77362, 77363, 77364]
def part2 : List ℕ := [77365, 77366, 77367, 77368, 77369, 77370, 77371, 77372, 77373, 77374, 77375, 77376, 77377, 77378, 77379, 77380]
def allParts : List ℕ := part0 ++ (part1 ++ (part2))
theorem parts_exact : allParts = List.range' 77333 48 := by decide
theorem part0_checked : part0.all ordOk3 = true := by decide
theorem part1_checked : part1.all ordOk3 = true := by decide
theorem part2_checked : part2.all ordOk3 = true := by decide
theorem chunk_checked : (List.range' 77333 48).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2)).mpr ⟨part1_checked, part2_checked⟩⟩
end Zimin.F42.Z3Full.Checks.Order28
