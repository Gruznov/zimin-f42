import Zimin.F42.Z3Full.Rows303

/-!
# Z3Full — check module `Branch20`: IDs 37411 … 37474

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the full table and
every live child below 54811 (`brOkKN 54811`), over `List.range' 37411 64`, proved in 4 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Branch20
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [37411, 37412, 37413, 37414, 37415, 37416, 37417, 37418, 37419, 37420, 37421, 37422, 37423, 37424, 37425, 37426]
def part1 : List ℕ := [37427, 37428, 37429, 37430, 37431, 37432, 37433, 37434, 37435, 37436, 37437, 37438, 37439, 37440, 37441, 37442]
def part2 : List ℕ := [37443, 37444, 37445, 37446, 37447, 37448, 37449, 37450, 37451, 37452, 37453, 37454, 37455, 37456, 37457, 37458]
def part3 : List ℕ := [37459, 37460, 37461, 37462, 37463, 37464, 37465, 37466, 37467, 37468, 37469, 37470, 37471, 37472, 37473, 37474]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3)))
theorem parts_exact : allParts = List.range' 37411 64 := by decide
theorem part0_checked : part0.all (brOkKN 54811) = true := by decide
theorem part1_checked : part1.all (brOkKN 54811) = true := by decide
theorem part2_checked : part2.all (brOkKN 54811) = true := by decide
theorem part3_checked : part3.all (brOkKN 54811) = true := by decide
theorem chunk_checked : (List.range' 37411 64).all (brOkKN 54811) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkKN 54811) part0 (part1 ++ (part2 ++ (part3)))).mpr ⟨part0_checked, (all_append_true (brOkKN 54811) part1 (part2 ++ (part3))).mpr ⟨part1_checked, (all_append_true (brOkKN 54811) part2 (part3)).mpr ⟨part2_checked, part3_checked⟩⟩⟩
end Zimin.F42.Z3Full.Checks.Branch20
