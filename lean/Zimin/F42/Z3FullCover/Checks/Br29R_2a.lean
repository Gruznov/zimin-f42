import Zimin.F42.Z3Full.Rows303

/-!
# Z3FullCover — covering module `Br29R_2a`: IDs 77365 … 77372

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the full table and no live
child (`brOkKN 0`: both extensions are cuts), over `List.range' 77365 8`, proved in 4 explicit parts of 2 IDs by plain
`decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.CoverChecks.Br29R_2a
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [77365, 77366]
def part1 : List ℕ := [77367, 77368]
def part2 : List ℕ := [77369, 77370]
def part3 : List ℕ := [77371, 77372]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3)))
theorem parts_exact : allParts = List.range' 77365 8 := by decide
theorem part0_checked : part0.all (brOkKN 0) = true := by decide
theorem part1_checked : part1.all (brOkKN 0) = true := by decide
theorem part2_checked : part2.all (brOkKN 0) = true := by decide
theorem part3_checked : part3.all (brOkKN 0) = true := by decide
theorem chunk_checked : (List.range' 77365 8).all (brOkKN 0) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkKN 0) part0 (part1 ++ (part2 ++ (part3)))).mpr ⟨part0_checked, (all_append_true (brOkKN 0) part1 (part2 ++ (part3))).mpr ⟨part1_checked, (all_append_true (brOkKN 0) part2 (part3)).mpr ⟨part2_checked, part3_checked⟩⟩⟩
end Zimin.F42.Z3Full.CoverChecks.Br29R_2a
