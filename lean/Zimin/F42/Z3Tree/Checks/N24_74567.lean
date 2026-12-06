import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_74567`: IDs 74567 … 74694

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 74567 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_74567
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨74567, by decide⟩,⟨74568, by decide⟩,⟨74569, by decide⟩,⟨74570, by decide⟩,⟨74571, by decide⟩,⟨74572, by decide⟩,⟨74573, by decide⟩,⟨74574, by decide⟩,⟨74575, by decide⟩,⟨74576, by decide⟩,⟨74577, by decide⟩,⟨74578, by decide⟩,⟨74579, by decide⟩,⟨74580, by decide⟩,⟨74581, by decide⟩,⟨74582, by decide⟩]
def part1 : List (Fin 77381) := [⟨74583, by decide⟩,⟨74584, by decide⟩,⟨74585, by decide⟩,⟨74586, by decide⟩,⟨74587, by decide⟩,⟨74588, by decide⟩,⟨74589, by decide⟩,⟨74590, by decide⟩,⟨74591, by decide⟩,⟨74592, by decide⟩,⟨74593, by decide⟩,⟨74594, by decide⟩,⟨74595, by decide⟩,⟨74596, by decide⟩,⟨74597, by decide⟩,⟨74598, by decide⟩]
def part2 : List (Fin 77381) := [⟨74599, by decide⟩,⟨74600, by decide⟩,⟨74601, by decide⟩,⟨74602, by decide⟩,⟨74603, by decide⟩,⟨74604, by decide⟩,⟨74605, by decide⟩,⟨74606, by decide⟩,⟨74607, by decide⟩,⟨74608, by decide⟩,⟨74609, by decide⟩,⟨74610, by decide⟩,⟨74611, by decide⟩,⟨74612, by decide⟩,⟨74613, by decide⟩,⟨74614, by decide⟩]
def part3 : List (Fin 77381) := [⟨74615, by decide⟩,⟨74616, by decide⟩,⟨74617, by decide⟩,⟨74618, by decide⟩,⟨74619, by decide⟩,⟨74620, by decide⟩,⟨74621, by decide⟩,⟨74622, by decide⟩,⟨74623, by decide⟩,⟨74624, by decide⟩,⟨74625, by decide⟩,⟨74626, by decide⟩,⟨74627, by decide⟩,⟨74628, by decide⟩,⟨74629, by decide⟩,⟨74630, by decide⟩]
def part4 : List (Fin 77381) := [⟨74631, by decide⟩,⟨74632, by decide⟩,⟨74633, by decide⟩,⟨74634, by decide⟩,⟨74635, by decide⟩,⟨74636, by decide⟩,⟨74637, by decide⟩,⟨74638, by decide⟩,⟨74639, by decide⟩,⟨74640, by decide⟩,⟨74641, by decide⟩,⟨74642, by decide⟩,⟨74643, by decide⟩,⟨74644, by decide⟩,⟨74645, by decide⟩,⟨74646, by decide⟩]
def part5 : List (Fin 77381) := [⟨74647, by decide⟩,⟨74648, by decide⟩,⟨74649, by decide⟩,⟨74650, by decide⟩,⟨74651, by decide⟩,⟨74652, by decide⟩,⟨74653, by decide⟩,⟨74654, by decide⟩,⟨74655, by decide⟩,⟨74656, by decide⟩,⟨74657, by decide⟩,⟨74658, by decide⟩,⟨74659, by decide⟩,⟨74660, by decide⟩,⟨74661, by decide⟩,⟨74662, by decide⟩]
def part6 : List (Fin 77381) := [⟨74663, by decide⟩,⟨74664, by decide⟩,⟨74665, by decide⟩,⟨74666, by decide⟩,⟨74667, by decide⟩,⟨74668, by decide⟩,⟨74669, by decide⟩,⟨74670, by decide⟩,⟨74671, by decide⟩,⟨74672, by decide⟩,⟨74673, by decide⟩,⟨74674, by decide⟩,⟨74675, by decide⟩,⟨74676, by decide⟩,⟨74677, by decide⟩,⟨74678, by decide⟩]
def part7 : List (Fin 77381) := [⟨74679, by decide⟩,⟨74680, by decide⟩,⟨74681, by decide⟩,⟨74682, by decide⟩,⟨74683, by decide⟩,⟨74684, by decide⟩,⟨74685, by decide⟩,⟨74686, by decide⟩,⟨74687, by decide⟩,⟨74688, by decide⟩,⟨74689, by decide⟩,⟨74690, by decide⟩,⟨74691, by decide⟩,⟨74692, by decide⟩,⟨74693, by decide⟩,⟨74694, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 74567 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 74567 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_74567
