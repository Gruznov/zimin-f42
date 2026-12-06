import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_40611`: IDs 40611 … 40738

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 40611 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_40611
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨40611, by decide⟩,⟨40612, by decide⟩,⟨40613, by decide⟩,⟨40614, by decide⟩,⟨40615, by decide⟩,⟨40616, by decide⟩,⟨40617, by decide⟩,⟨40618, by decide⟩,⟨40619, by decide⟩,⟨40620, by decide⟩,⟨40621, by decide⟩,⟨40622, by decide⟩,⟨40623, by decide⟩,⟨40624, by decide⟩,⟨40625, by decide⟩,⟨40626, by decide⟩]
def part1 : List (Fin 77381) := [⟨40627, by decide⟩,⟨40628, by decide⟩,⟨40629, by decide⟩,⟨40630, by decide⟩,⟨40631, by decide⟩,⟨40632, by decide⟩,⟨40633, by decide⟩,⟨40634, by decide⟩,⟨40635, by decide⟩,⟨40636, by decide⟩,⟨40637, by decide⟩,⟨40638, by decide⟩,⟨40639, by decide⟩,⟨40640, by decide⟩,⟨40641, by decide⟩,⟨40642, by decide⟩]
def part2 : List (Fin 77381) := [⟨40643, by decide⟩,⟨40644, by decide⟩,⟨40645, by decide⟩,⟨40646, by decide⟩,⟨40647, by decide⟩,⟨40648, by decide⟩,⟨40649, by decide⟩,⟨40650, by decide⟩,⟨40651, by decide⟩,⟨40652, by decide⟩,⟨40653, by decide⟩,⟨40654, by decide⟩,⟨40655, by decide⟩,⟨40656, by decide⟩,⟨40657, by decide⟩,⟨40658, by decide⟩]
def part3 : List (Fin 77381) := [⟨40659, by decide⟩,⟨40660, by decide⟩,⟨40661, by decide⟩,⟨40662, by decide⟩,⟨40663, by decide⟩,⟨40664, by decide⟩,⟨40665, by decide⟩,⟨40666, by decide⟩,⟨40667, by decide⟩,⟨40668, by decide⟩,⟨40669, by decide⟩,⟨40670, by decide⟩,⟨40671, by decide⟩,⟨40672, by decide⟩,⟨40673, by decide⟩,⟨40674, by decide⟩]
def part4 : List (Fin 77381) := [⟨40675, by decide⟩,⟨40676, by decide⟩,⟨40677, by decide⟩,⟨40678, by decide⟩,⟨40679, by decide⟩,⟨40680, by decide⟩,⟨40681, by decide⟩,⟨40682, by decide⟩,⟨40683, by decide⟩,⟨40684, by decide⟩,⟨40685, by decide⟩,⟨40686, by decide⟩,⟨40687, by decide⟩,⟨40688, by decide⟩,⟨40689, by decide⟩,⟨40690, by decide⟩]
def part5 : List (Fin 77381) := [⟨40691, by decide⟩,⟨40692, by decide⟩,⟨40693, by decide⟩,⟨40694, by decide⟩,⟨40695, by decide⟩,⟨40696, by decide⟩,⟨40697, by decide⟩,⟨40698, by decide⟩,⟨40699, by decide⟩,⟨40700, by decide⟩,⟨40701, by decide⟩,⟨40702, by decide⟩,⟨40703, by decide⟩,⟨40704, by decide⟩,⟨40705, by decide⟩,⟨40706, by decide⟩]
def part6 : List (Fin 77381) := [⟨40707, by decide⟩,⟨40708, by decide⟩,⟨40709, by decide⟩,⟨40710, by decide⟩,⟨40711, by decide⟩,⟨40712, by decide⟩,⟨40713, by decide⟩,⟨40714, by decide⟩,⟨40715, by decide⟩,⟨40716, by decide⟩,⟨40717, by decide⟩,⟨40718, by decide⟩,⟨40719, by decide⟩,⟨40720, by decide⟩,⟨40721, by decide⟩,⟨40722, by decide⟩]
def part7 : List (Fin 77381) := [⟨40723, by decide⟩,⟨40724, by decide⟩,⟨40725, by decide⟩,⟨40726, by decide⟩,⟨40727, by decide⟩,⟨40728, by decide⟩,⟨40729, by decide⟩,⟨40730, by decide⟩,⟨40731, by decide⟩,⟨40732, by decide⟩,⟨40733, by decide⟩,⟨40734, by decide⟩,⟨40735, by decide⟩,⟨40736, by decide⟩,⟨40737, by decide⟩,⟨40738, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 40611 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 40611 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_40611
