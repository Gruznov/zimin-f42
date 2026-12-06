import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_14615`: IDs 14615 … 14742

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 14615 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_14615
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨14615, by decide⟩,⟨14616, by decide⟩,⟨14617, by decide⟩,⟨14618, by decide⟩,⟨14619, by decide⟩,⟨14620, by decide⟩,⟨14621, by decide⟩,⟨14622, by decide⟩,⟨14623, by decide⟩,⟨14624, by decide⟩,⟨14625, by decide⟩,⟨14626, by decide⟩,⟨14627, by decide⟩,⟨14628, by decide⟩,⟨14629, by decide⟩,⟨14630, by decide⟩]
def part1 : List (Fin 77381) := [⟨14631, by decide⟩,⟨14632, by decide⟩,⟨14633, by decide⟩,⟨14634, by decide⟩,⟨14635, by decide⟩,⟨14636, by decide⟩,⟨14637, by decide⟩,⟨14638, by decide⟩,⟨14639, by decide⟩,⟨14640, by decide⟩,⟨14641, by decide⟩,⟨14642, by decide⟩,⟨14643, by decide⟩,⟨14644, by decide⟩,⟨14645, by decide⟩,⟨14646, by decide⟩]
def part2 : List (Fin 77381) := [⟨14647, by decide⟩,⟨14648, by decide⟩,⟨14649, by decide⟩,⟨14650, by decide⟩,⟨14651, by decide⟩,⟨14652, by decide⟩,⟨14653, by decide⟩,⟨14654, by decide⟩,⟨14655, by decide⟩,⟨14656, by decide⟩,⟨14657, by decide⟩,⟨14658, by decide⟩,⟨14659, by decide⟩,⟨14660, by decide⟩,⟨14661, by decide⟩,⟨14662, by decide⟩]
def part3 : List (Fin 77381) := [⟨14663, by decide⟩,⟨14664, by decide⟩,⟨14665, by decide⟩,⟨14666, by decide⟩,⟨14667, by decide⟩,⟨14668, by decide⟩,⟨14669, by decide⟩,⟨14670, by decide⟩,⟨14671, by decide⟩,⟨14672, by decide⟩,⟨14673, by decide⟩,⟨14674, by decide⟩,⟨14675, by decide⟩,⟨14676, by decide⟩,⟨14677, by decide⟩,⟨14678, by decide⟩]
def part4 : List (Fin 77381) := [⟨14679, by decide⟩,⟨14680, by decide⟩,⟨14681, by decide⟩,⟨14682, by decide⟩,⟨14683, by decide⟩,⟨14684, by decide⟩,⟨14685, by decide⟩,⟨14686, by decide⟩,⟨14687, by decide⟩,⟨14688, by decide⟩,⟨14689, by decide⟩,⟨14690, by decide⟩,⟨14691, by decide⟩,⟨14692, by decide⟩,⟨14693, by decide⟩,⟨14694, by decide⟩]
def part5 : List (Fin 77381) := [⟨14695, by decide⟩,⟨14696, by decide⟩,⟨14697, by decide⟩,⟨14698, by decide⟩,⟨14699, by decide⟩,⟨14700, by decide⟩,⟨14701, by decide⟩,⟨14702, by decide⟩,⟨14703, by decide⟩,⟨14704, by decide⟩,⟨14705, by decide⟩,⟨14706, by decide⟩,⟨14707, by decide⟩,⟨14708, by decide⟩,⟨14709, by decide⟩,⟨14710, by decide⟩]
def part6 : List (Fin 77381) := [⟨14711, by decide⟩,⟨14712, by decide⟩,⟨14713, by decide⟩,⟨14714, by decide⟩,⟨14715, by decide⟩,⟨14716, by decide⟩,⟨14717, by decide⟩,⟨14718, by decide⟩,⟨14719, by decide⟩,⟨14720, by decide⟩,⟨14721, by decide⟩,⟨14722, by decide⟩,⟨14723, by decide⟩,⟨14724, by decide⟩,⟨14725, by decide⟩,⟨14726, by decide⟩]
def part7 : List (Fin 77381) := [⟨14727, by decide⟩,⟨14728, by decide⟩,⟨14729, by decide⟩,⟨14730, by decide⟩,⟨14731, by decide⟩,⟨14732, by decide⟩,⟨14733, by decide⟩,⟨14734, by decide⟩,⟨14735, by decide⟩,⟨14736, by decide⟩,⟨14737, by decide⟩,⟨14738, by decide⟩,⟨14739, by decide⟩,⟨14740, by decide⟩,⟨14741, by decide⟩,⟨14742, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 14615 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 14615 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_14615
