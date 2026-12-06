import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O18_37345`: IDs 37345 … 37410

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 37345 66`, in 5 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O18_37345
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [37345, 37346, 37347, 37348, 37349, 37350, 37351, 37352, 37353, 37354, 37355, 37356, 37357, 37358, 37359, 37360]
def part1 : List ℕ := [37361, 37362, 37363, 37364, 37365, 37366, 37367, 37368, 37369, 37370, 37371, 37372, 37373, 37374, 37375, 37376]
def part2 : List ℕ := [37377, 37378, 37379, 37380, 37381, 37382, 37383, 37384, 37385, 37386, 37387, 37388, 37389, 37390, 37391, 37392]
def part3 : List ℕ := [37393, 37394, 37395, 37396, 37397, 37398, 37399, 37400, 37401, 37402, 37403, 37404, 37405, 37406, 37407, 37408]
def part4 : List ℕ := [37409, 37410]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4))))
theorem parts_exact : allParts = List.range' 37345 66 := by decide +kernel
theorem part0_checked : part0.all ordOk3 = true := by decide +kernel
theorem part1_checked : part1.all ordOk3 = true := by decide +kernel
theorem part2_checked : part2.all ordOk3 = true := by decide +kernel
theorem part3_checked : part3.all ordOk3 = true := by decide +kernel
theorem part4_checked : part4.all ordOk3 = true := by decide +kernel
theorem chunk_checked : (List.range' 37345 66).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2 ++ (part3 ++ (part4))))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2 ++ (part3 ++ (part4)))).mpr ⟨part1_checked, (all_append_true ordOk3 part2 (part3 ++ (part4))).mpr ⟨part2_checked, (all_append_true ordOk3 part3 (part4)).mpr ⟨part3_checked, part4_checked⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.O18_37345
