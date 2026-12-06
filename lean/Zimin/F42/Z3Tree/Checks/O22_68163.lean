import Zimin.F42.Z3Full.Rows303

/-!
# Full tree — order / length checks `O22_68163`: IDs 68163 … 68186

`chunk_checked`: the length of `wordAt3 k` equals its class `lenOf3 k` and, below 77380, the shortlex key strictly
increases from `k` to `k + 1` (`ordOk3`), over `List.range' 68163 24`, in 2 explicit parts of at most 16 IDs
by `decide +kernel` (kernel reduction only) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.O22_68163
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Full
def part0 : List ℕ := [68163, 68164, 68165, 68166, 68167, 68168, 68169, 68170, 68171, 68172, 68173, 68174, 68175, 68176, 68177, 68178]
def part1 : List ℕ := [68179, 68180, 68181, 68182, 68183, 68184, 68185, 68186]
def allParts : List ℕ := part0 ++ (part1)
theorem parts_exact : allParts = List.range' 68163 24 := by decide +kernel
theorem part0_checked : part0.all ordOk3 = true := by decide +kernel
theorem part1_checked : part1.all ordOk3 = true := by decide +kernel
theorem chunk_checked : (List.range' 68163 24).all ordOk3 = true := by
  rw [← parts_exact]
  exact (all_append_true ordOk3 part0 (part1)).mpr ⟨part0_checked, part1_checked⟩
end Zimin.F42.Z3Tree.Checks.O22_68163
