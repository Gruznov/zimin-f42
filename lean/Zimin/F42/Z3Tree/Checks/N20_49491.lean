import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49491`: IDs 49491 … 49618

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49491 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49491
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49491, by decide⟩,⟨49492, by decide⟩,⟨49493, by decide⟩,⟨49494, by decide⟩,⟨49495, by decide⟩,⟨49496, by decide⟩,⟨49497, by decide⟩,⟨49498, by decide⟩,⟨49499, by decide⟩,⟨49500, by decide⟩,⟨49501, by decide⟩,⟨49502, by decide⟩,⟨49503, by decide⟩,⟨49504, by decide⟩,⟨49505, by decide⟩,⟨49506, by decide⟩]
def part1 : List (Fin 77381) := [⟨49507, by decide⟩,⟨49508, by decide⟩,⟨49509, by decide⟩,⟨49510, by decide⟩,⟨49511, by decide⟩,⟨49512, by decide⟩,⟨49513, by decide⟩,⟨49514, by decide⟩,⟨49515, by decide⟩,⟨49516, by decide⟩,⟨49517, by decide⟩,⟨49518, by decide⟩,⟨49519, by decide⟩,⟨49520, by decide⟩,⟨49521, by decide⟩,⟨49522, by decide⟩]
def part2 : List (Fin 77381) := [⟨49523, by decide⟩,⟨49524, by decide⟩,⟨49525, by decide⟩,⟨49526, by decide⟩,⟨49527, by decide⟩,⟨49528, by decide⟩,⟨49529, by decide⟩,⟨49530, by decide⟩,⟨49531, by decide⟩,⟨49532, by decide⟩,⟨49533, by decide⟩,⟨49534, by decide⟩,⟨49535, by decide⟩,⟨49536, by decide⟩,⟨49537, by decide⟩,⟨49538, by decide⟩]
def part3 : List (Fin 77381) := [⟨49539, by decide⟩,⟨49540, by decide⟩,⟨49541, by decide⟩,⟨49542, by decide⟩,⟨49543, by decide⟩,⟨49544, by decide⟩,⟨49545, by decide⟩,⟨49546, by decide⟩,⟨49547, by decide⟩,⟨49548, by decide⟩,⟨49549, by decide⟩,⟨49550, by decide⟩,⟨49551, by decide⟩,⟨49552, by decide⟩,⟨49553, by decide⟩,⟨49554, by decide⟩]
def part4 : List (Fin 77381) := [⟨49555, by decide⟩,⟨49556, by decide⟩,⟨49557, by decide⟩,⟨49558, by decide⟩,⟨49559, by decide⟩,⟨49560, by decide⟩,⟨49561, by decide⟩,⟨49562, by decide⟩,⟨49563, by decide⟩,⟨49564, by decide⟩,⟨49565, by decide⟩,⟨49566, by decide⟩,⟨49567, by decide⟩,⟨49568, by decide⟩,⟨49569, by decide⟩,⟨49570, by decide⟩]
def part5 : List (Fin 77381) := [⟨49571, by decide⟩,⟨49572, by decide⟩,⟨49573, by decide⟩,⟨49574, by decide⟩,⟨49575, by decide⟩,⟨49576, by decide⟩,⟨49577, by decide⟩,⟨49578, by decide⟩,⟨49579, by decide⟩,⟨49580, by decide⟩,⟨49581, by decide⟩,⟨49582, by decide⟩,⟨49583, by decide⟩,⟨49584, by decide⟩,⟨49585, by decide⟩,⟨49586, by decide⟩]
def part6 : List (Fin 77381) := [⟨49587, by decide⟩,⟨49588, by decide⟩,⟨49589, by decide⟩,⟨49590, by decide⟩,⟨49591, by decide⟩,⟨49592, by decide⟩,⟨49593, by decide⟩,⟨49594, by decide⟩,⟨49595, by decide⟩,⟨49596, by decide⟩,⟨49597, by decide⟩,⟨49598, by decide⟩,⟨49599, by decide⟩,⟨49600, by decide⟩,⟨49601, by decide⟩,⟨49602, by decide⟩]
def part7 : List (Fin 77381) := [⟨49603, by decide⟩,⟨49604, by decide⟩,⟨49605, by decide⟩,⟨49606, by decide⟩,⟨49607, by decide⟩,⟨49608, by decide⟩,⟨49609, by decide⟩,⟨49610, by decide⟩,⟨49611, by decide⟩,⟨49612, by decide⟩,⟨49613, by decide⟩,⟨49614, by decide⟩,⟨49615, by decide⟩,⟨49616, by decide⟩,⟨49617, by decide⟩,⟨49618, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49491 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49491 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49491
