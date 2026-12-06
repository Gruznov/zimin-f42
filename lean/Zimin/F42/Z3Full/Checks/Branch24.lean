import Zimin.F42.Z3Full.Rows303

/-!
# Z3Full — check module `Branch24`: IDs 68187 … 68218

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the full table and
every live child below 75037 (`brOkKN 75037`), over `List.range' 68187 32`, proved in 2 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Branch24
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [68187, 68188, 68189, 68190, 68191, 68192, 68193, 68194, 68195, 68196, 68197, 68198, 68199, 68200, 68201, 68202]
def part1 : List ℕ := [68203, 68204, 68205, 68206, 68207, 68208, 68209, 68210, 68211, 68212, 68213, 68214, 68215, 68216, 68217, 68218]
def allParts : List ℕ := part0 ++ (part1)
theorem parts_exact : allParts = List.range' 68187 32 := by decide
theorem part0_checked : part0.all (brOkKN 75037) = true := by decide
theorem part1_checked : part1.all (brOkKN 75037) = true := by decide
theorem chunk_checked : (List.range' 68187 32).all (brOkKN 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkKN 75037) part0 (part1)).mpr ⟨part0_checked, part1_checked⟩
end Zimin.F42.Z3Full.Checks.Branch24
