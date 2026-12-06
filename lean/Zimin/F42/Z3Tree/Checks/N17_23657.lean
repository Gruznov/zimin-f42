import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23657`: IDs 23657 … 23784

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23657 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23657
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23657, by decide⟩,⟨23658, by decide⟩,⟨23659, by decide⟩,⟨23660, by decide⟩,⟨23661, by decide⟩,⟨23662, by decide⟩,⟨23663, by decide⟩,⟨23664, by decide⟩,⟨23665, by decide⟩,⟨23666, by decide⟩,⟨23667, by decide⟩,⟨23668, by decide⟩,⟨23669, by decide⟩,⟨23670, by decide⟩,⟨23671, by decide⟩,⟨23672, by decide⟩]
def part1 : List (Fin 77381) := [⟨23673, by decide⟩,⟨23674, by decide⟩,⟨23675, by decide⟩,⟨23676, by decide⟩,⟨23677, by decide⟩,⟨23678, by decide⟩,⟨23679, by decide⟩,⟨23680, by decide⟩,⟨23681, by decide⟩,⟨23682, by decide⟩,⟨23683, by decide⟩,⟨23684, by decide⟩,⟨23685, by decide⟩,⟨23686, by decide⟩,⟨23687, by decide⟩,⟨23688, by decide⟩]
def part2 : List (Fin 77381) := [⟨23689, by decide⟩,⟨23690, by decide⟩,⟨23691, by decide⟩,⟨23692, by decide⟩,⟨23693, by decide⟩,⟨23694, by decide⟩,⟨23695, by decide⟩,⟨23696, by decide⟩,⟨23697, by decide⟩,⟨23698, by decide⟩,⟨23699, by decide⟩,⟨23700, by decide⟩,⟨23701, by decide⟩,⟨23702, by decide⟩,⟨23703, by decide⟩,⟨23704, by decide⟩]
def part3 : List (Fin 77381) := [⟨23705, by decide⟩,⟨23706, by decide⟩,⟨23707, by decide⟩,⟨23708, by decide⟩,⟨23709, by decide⟩,⟨23710, by decide⟩,⟨23711, by decide⟩,⟨23712, by decide⟩,⟨23713, by decide⟩,⟨23714, by decide⟩,⟨23715, by decide⟩,⟨23716, by decide⟩,⟨23717, by decide⟩,⟨23718, by decide⟩,⟨23719, by decide⟩,⟨23720, by decide⟩]
def part4 : List (Fin 77381) := [⟨23721, by decide⟩,⟨23722, by decide⟩,⟨23723, by decide⟩,⟨23724, by decide⟩,⟨23725, by decide⟩,⟨23726, by decide⟩,⟨23727, by decide⟩,⟨23728, by decide⟩,⟨23729, by decide⟩,⟨23730, by decide⟩,⟨23731, by decide⟩,⟨23732, by decide⟩,⟨23733, by decide⟩,⟨23734, by decide⟩,⟨23735, by decide⟩,⟨23736, by decide⟩]
def part5 : List (Fin 77381) := [⟨23737, by decide⟩,⟨23738, by decide⟩,⟨23739, by decide⟩,⟨23740, by decide⟩,⟨23741, by decide⟩,⟨23742, by decide⟩,⟨23743, by decide⟩,⟨23744, by decide⟩,⟨23745, by decide⟩,⟨23746, by decide⟩,⟨23747, by decide⟩,⟨23748, by decide⟩,⟨23749, by decide⟩,⟨23750, by decide⟩,⟨23751, by decide⟩,⟨23752, by decide⟩]
def part6 : List (Fin 77381) := [⟨23753, by decide⟩,⟨23754, by decide⟩,⟨23755, by decide⟩,⟨23756, by decide⟩,⟨23757, by decide⟩,⟨23758, by decide⟩,⟨23759, by decide⟩,⟨23760, by decide⟩,⟨23761, by decide⟩,⟨23762, by decide⟩,⟨23763, by decide⟩,⟨23764, by decide⟩,⟨23765, by decide⟩,⟨23766, by decide⟩,⟨23767, by decide⟩,⟨23768, by decide⟩]
def part7 : List (Fin 77381) := [⟨23769, by decide⟩,⟨23770, by decide⟩,⟨23771, by decide⟩,⟨23772, by decide⟩,⟨23773, by decide⟩,⟨23774, by decide⟩,⟨23775, by decide⟩,⟨23776, by decide⟩,⟨23777, by decide⟩,⟨23778, by decide⟩,⟨23779, by decide⟩,⟨23780, by decide⟩,⟨23781, by decide⟩,⟨23782, by decide⟩,⟨23783, by decide⟩,⟨23784, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23657 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23657 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23657
