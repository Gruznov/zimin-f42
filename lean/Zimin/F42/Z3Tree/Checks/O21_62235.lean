import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O21_62235`: IDs 62235 … 62274

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 62235 40`, in 3 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O21_62235
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [62235, 62236, 62237, 62238, 62239, 62240, 62241, 62242, 62243, 62244, 62245, 62246, 62247, 62248, 62249, 62250]
def part1 : List ℕ := [62251, 62252, 62253, 62254, 62255, 62256, 62257, 62258, 62259, 62260, 62261, 62262, 62263, 62264, 62265, 62266]
def part2 : List ℕ := [62267, 62268, 62269, 62270, 62271, 62272, 62273, 62274]
def allParts : List ℕ := part0 ++ (part1 ++ (part2))
theorem parts_exact : allParts = List.range' 62235 40 := by decide +kernel
theorem part0_checked : part0.all ordOk3 = true := by decide +kernel
theorem part1_checked : part1.all ordOk3 = true := by decide +kernel
theorem part2_checked : part2.all ordOk3 = true := by decide +kernel
theorem chunk_checked : (List.range' 62235 40).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2)).mpr ⟨part1_checked, part2_checked⟩⟩
end Zimin.F42.Z3Tree.Checks.O21_62235
