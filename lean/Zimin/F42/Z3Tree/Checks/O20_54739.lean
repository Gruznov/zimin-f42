import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O20_54739`: IDs 54739 … 54810

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 54739 72`, in 5 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O20_54739
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [54739, 54740, 54741, 54742, 54743, 54744, 54745, 54746, 54747, 54748, 54749, 54750, 54751, 54752, 54753, 54754]
def part1 : List ℕ := [54755, 54756, 54757, 54758, 54759, 54760, 54761, 54762, 54763, 54764, 54765, 54766, 54767, 54768, 54769, 54770]
def part2 : List ℕ := [54771, 54772, 54773, 54774, 54775, 54776, 54777, 54778, 54779, 54780, 54781, 54782, 54783, 54784, 54785, 54786]
def part3 : List ℕ := [54787, 54788, 54789, 54790, 54791, 54792, 54793, 54794, 54795, 54796, 54797, 54798, 54799, 54800, 54801, 54802]
def part4 : List ℕ := [54803, 54804, 54805, 54806, 54807, 54808, 54809, 54810]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4))))
theorem parts_exact : allParts = List.range' 54739 72 := by decide +kernel
theorem part0_checked : part0.all ordOk3 = true := by decide +kernel
theorem part1_checked : part1.all ordOk3 = true := by decide +kernel
theorem part2_checked : part2.all ordOk3 = true := by decide +kernel
theorem part3_checked : part3.all ordOk3 = true := by decide +kernel
theorem part4_checked : part4.all ordOk3 = true := by decide +kernel
theorem chunk_checked : (List.range' 54739 72).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1 ++ (part2 ++ (part3 ++ (part4))))).mpr ⟨part0_checked, (all_append_true ordOk3 part1 (part2 ++ (part3 ++ (part4)))).mpr ⟨part1_checked, (all_append_true ordOk3 part2 (part3 ++ (part4))).mpr ⟨part2_checked, (all_append_true ordOk3 part3 (part4)).mpr ⟨part3_checked, part4_checked⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.O20_54739
