import Zimin.F42.Z3Full.Rows303

/-!
# Z3Full — check module `Branch29_0`: IDs 77333 … 77348

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the full table and no live
child (`brOkKN 0`: both extensions are cuts), over `List.range' 77333 16`, proved in 1 explicit part of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Branch29_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [77333, 77334, 77335, 77336, 77337, 77338, 77339, 77340, 77341, 77342, 77343, 77344, 77345, 77346, 77347, 77348]
def allParts : List ℕ := part0
theorem parts_exact : allParts = List.range' 77333 16 := by decide
theorem part0_checked : part0.all (brOkKN 0) = true := by decide
theorem chunk_checked : (List.range' 77333 16).all (brOkKN 0) = true := by
  rw [← parts_exact]
  exact part0_checked
end Zimin.F42.Z3Full.Checks.Branch29_0
