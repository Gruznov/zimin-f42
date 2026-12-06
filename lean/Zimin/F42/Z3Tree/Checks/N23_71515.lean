import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71515`: IDs 71515 … 71642

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71515 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71515
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71515, by decide⟩,⟨71516, by decide⟩,⟨71517, by decide⟩,⟨71518, by decide⟩,⟨71519, by decide⟩,⟨71520, by decide⟩,⟨71521, by decide⟩,⟨71522, by decide⟩,⟨71523, by decide⟩,⟨71524, by decide⟩,⟨71525, by decide⟩,⟨71526, by decide⟩,⟨71527, by decide⟩,⟨71528, by decide⟩,⟨71529, by decide⟩,⟨71530, by decide⟩]
def part1 : List (Fin 77381) := [⟨71531, by decide⟩,⟨71532, by decide⟩,⟨71533, by decide⟩,⟨71534, by decide⟩,⟨71535, by decide⟩,⟨71536, by decide⟩,⟨71537, by decide⟩,⟨71538, by decide⟩,⟨71539, by decide⟩,⟨71540, by decide⟩,⟨71541, by decide⟩,⟨71542, by decide⟩,⟨71543, by decide⟩,⟨71544, by decide⟩,⟨71545, by decide⟩,⟨71546, by decide⟩]
def part2 : List (Fin 77381) := [⟨71547, by decide⟩,⟨71548, by decide⟩,⟨71549, by decide⟩,⟨71550, by decide⟩,⟨71551, by decide⟩,⟨71552, by decide⟩,⟨71553, by decide⟩,⟨71554, by decide⟩,⟨71555, by decide⟩,⟨71556, by decide⟩,⟨71557, by decide⟩,⟨71558, by decide⟩,⟨71559, by decide⟩,⟨71560, by decide⟩,⟨71561, by decide⟩,⟨71562, by decide⟩]
def part3 : List (Fin 77381) := [⟨71563, by decide⟩,⟨71564, by decide⟩,⟨71565, by decide⟩,⟨71566, by decide⟩,⟨71567, by decide⟩,⟨71568, by decide⟩,⟨71569, by decide⟩,⟨71570, by decide⟩,⟨71571, by decide⟩,⟨71572, by decide⟩,⟨71573, by decide⟩,⟨71574, by decide⟩,⟨71575, by decide⟩,⟨71576, by decide⟩,⟨71577, by decide⟩,⟨71578, by decide⟩]
def part4 : List (Fin 77381) := [⟨71579, by decide⟩,⟨71580, by decide⟩,⟨71581, by decide⟩,⟨71582, by decide⟩,⟨71583, by decide⟩,⟨71584, by decide⟩,⟨71585, by decide⟩,⟨71586, by decide⟩,⟨71587, by decide⟩,⟨71588, by decide⟩,⟨71589, by decide⟩,⟨71590, by decide⟩,⟨71591, by decide⟩,⟨71592, by decide⟩,⟨71593, by decide⟩,⟨71594, by decide⟩]
def part5 : List (Fin 77381) := [⟨71595, by decide⟩,⟨71596, by decide⟩,⟨71597, by decide⟩,⟨71598, by decide⟩,⟨71599, by decide⟩,⟨71600, by decide⟩,⟨71601, by decide⟩,⟨71602, by decide⟩,⟨71603, by decide⟩,⟨71604, by decide⟩,⟨71605, by decide⟩,⟨71606, by decide⟩,⟨71607, by decide⟩,⟨71608, by decide⟩,⟨71609, by decide⟩,⟨71610, by decide⟩]
def part6 : List (Fin 77381) := [⟨71611, by decide⟩,⟨71612, by decide⟩,⟨71613, by decide⟩,⟨71614, by decide⟩,⟨71615, by decide⟩,⟨71616, by decide⟩,⟨71617, by decide⟩,⟨71618, by decide⟩,⟨71619, by decide⟩,⟨71620, by decide⟩,⟨71621, by decide⟩,⟨71622, by decide⟩,⟨71623, by decide⟩,⟨71624, by decide⟩,⟨71625, by decide⟩,⟨71626, by decide⟩]
def part7 : List (Fin 77381) := [⟨71627, by decide⟩,⟨71628, by decide⟩,⟨71629, by decide⟩,⟨71630, by decide⟩,⟨71631, by decide⟩,⟨71632, by decide⟩,⟨71633, by decide⟩,⟨71634, by decide⟩,⟨71635, by decide⟩,⟨71636, by decide⟩,⟨71637, by decide⟩,⟨71638, by decide⟩,⟨71639, by decide⟩,⟨71640, by decide⟩,⟨71641, by decide⟩,⟨71642, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71515 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71515 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71515
