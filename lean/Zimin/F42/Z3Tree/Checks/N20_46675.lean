import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_46675`: IDs 46675 … 46802

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 46675 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_46675
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨46675, by decide⟩,⟨46676, by decide⟩,⟨46677, by decide⟩,⟨46678, by decide⟩,⟨46679, by decide⟩,⟨46680, by decide⟩,⟨46681, by decide⟩,⟨46682, by decide⟩,⟨46683, by decide⟩,⟨46684, by decide⟩,⟨46685, by decide⟩,⟨46686, by decide⟩,⟨46687, by decide⟩,⟨46688, by decide⟩,⟨46689, by decide⟩,⟨46690, by decide⟩]
def part1 : List (Fin 77381) := [⟨46691, by decide⟩,⟨46692, by decide⟩,⟨46693, by decide⟩,⟨46694, by decide⟩,⟨46695, by decide⟩,⟨46696, by decide⟩,⟨46697, by decide⟩,⟨46698, by decide⟩,⟨46699, by decide⟩,⟨46700, by decide⟩,⟨46701, by decide⟩,⟨46702, by decide⟩,⟨46703, by decide⟩,⟨46704, by decide⟩,⟨46705, by decide⟩,⟨46706, by decide⟩]
def part2 : List (Fin 77381) := [⟨46707, by decide⟩,⟨46708, by decide⟩,⟨46709, by decide⟩,⟨46710, by decide⟩,⟨46711, by decide⟩,⟨46712, by decide⟩,⟨46713, by decide⟩,⟨46714, by decide⟩,⟨46715, by decide⟩,⟨46716, by decide⟩,⟨46717, by decide⟩,⟨46718, by decide⟩,⟨46719, by decide⟩,⟨46720, by decide⟩,⟨46721, by decide⟩,⟨46722, by decide⟩]
def part3 : List (Fin 77381) := [⟨46723, by decide⟩,⟨46724, by decide⟩,⟨46725, by decide⟩,⟨46726, by decide⟩,⟨46727, by decide⟩,⟨46728, by decide⟩,⟨46729, by decide⟩,⟨46730, by decide⟩,⟨46731, by decide⟩,⟨46732, by decide⟩,⟨46733, by decide⟩,⟨46734, by decide⟩,⟨46735, by decide⟩,⟨46736, by decide⟩,⟨46737, by decide⟩,⟨46738, by decide⟩]
def part4 : List (Fin 77381) := [⟨46739, by decide⟩,⟨46740, by decide⟩,⟨46741, by decide⟩,⟨46742, by decide⟩,⟨46743, by decide⟩,⟨46744, by decide⟩,⟨46745, by decide⟩,⟨46746, by decide⟩,⟨46747, by decide⟩,⟨46748, by decide⟩,⟨46749, by decide⟩,⟨46750, by decide⟩,⟨46751, by decide⟩,⟨46752, by decide⟩,⟨46753, by decide⟩,⟨46754, by decide⟩]
def part5 : List (Fin 77381) := [⟨46755, by decide⟩,⟨46756, by decide⟩,⟨46757, by decide⟩,⟨46758, by decide⟩,⟨46759, by decide⟩,⟨46760, by decide⟩,⟨46761, by decide⟩,⟨46762, by decide⟩,⟨46763, by decide⟩,⟨46764, by decide⟩,⟨46765, by decide⟩,⟨46766, by decide⟩,⟨46767, by decide⟩,⟨46768, by decide⟩,⟨46769, by decide⟩,⟨46770, by decide⟩]
def part6 : List (Fin 77381) := [⟨46771, by decide⟩,⟨46772, by decide⟩,⟨46773, by decide⟩,⟨46774, by decide⟩,⟨46775, by decide⟩,⟨46776, by decide⟩,⟨46777, by decide⟩,⟨46778, by decide⟩,⟨46779, by decide⟩,⟨46780, by decide⟩,⟨46781, by decide⟩,⟨46782, by decide⟩,⟨46783, by decide⟩,⟨46784, by decide⟩,⟨46785, by decide⟩,⟨46786, by decide⟩]
def part7 : List (Fin 77381) := [⟨46787, by decide⟩,⟨46788, by decide⟩,⟨46789, by decide⟩,⟨46790, by decide⟩,⟨46791, by decide⟩,⟨46792, by decide⟩,⟨46793, by decide⟩,⟨46794, by decide⟩,⟨46795, by decide⟩,⟨46796, by decide⟩,⟨46797, by decide⟩,⟨46798, by decide⟩,⟨46799, by decide⟩,⟨46800, by decide⟩,⟨46801, by decide⟩,⟨46802, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 46675 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 46675 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_46675
