import Zimin.F42.Z3Upto12.Rows12

/-!
# Z3Upto12 — check module `B8`: IDs 2523 … 2558

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the extended table
and every live child below 4219 (`brOkQN`), over `List.range' 2523 36`, proved in 3 explicit parts of at most 16 IDs
by plain `decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Checks.B8
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [2523, 2524, 2525, 2526, 2527, 2528, 2529, 2530, 2531, 2532, 2533, 2534, 2535, 2536, 2537, 2538]
def part1 : List ℕ := [2539, 2540, 2541, 2542, 2543, 2544, 2545, 2546, 2547, 2548, 2549, 2550, 2551, 2552, 2553, 2554]
def part2 : List ℕ := [2555, 2556, 2557, 2558]
def allParts : List ℕ := part0 ++ (part1 ++ (part2))
theorem parts_exact : allParts = List.range' 2523 36 := by decide
theorem part0_checked : part0.all brOkQN = true := by decide
theorem part1_checked : part1.all brOkQN = true := by decide
theorem part2_checked : part2.all brOkQN = true := by decide
theorem chunk_checked : (List.range' 2523 36).all brOkQN = true := by
  rw [← parts_exact]
  exact (all_append_true brOkQN part0 (part1 ++ (part2))).mpr ⟨part0_checked, (all_append_true brOkQN part1 (part2)).mpr ⟨part1_checked, part2_checked⟩⟩
end Zimin.F42.Z3Upto12.Checks.B8
