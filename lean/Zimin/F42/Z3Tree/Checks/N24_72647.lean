import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N24_72647`: IDs 72647 … 72774

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 72647 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N24_72647
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨72647, by decide⟩,⟨72648, by decide⟩,⟨72649, by decide⟩,⟨72650, by decide⟩,⟨72651, by decide⟩,⟨72652, by decide⟩,⟨72653, by decide⟩,⟨72654, by decide⟩,⟨72655, by decide⟩,⟨72656, by decide⟩,⟨72657, by decide⟩,⟨72658, by decide⟩,⟨72659, by decide⟩,⟨72660, by decide⟩,⟨72661, by decide⟩,⟨72662, by decide⟩]
def part1 : List (Fin 77381) := [⟨72663, by decide⟩,⟨72664, by decide⟩,⟨72665, by decide⟩,⟨72666, by decide⟩,⟨72667, by decide⟩,⟨72668, by decide⟩,⟨72669, by decide⟩,⟨72670, by decide⟩,⟨72671, by decide⟩,⟨72672, by decide⟩,⟨72673, by decide⟩,⟨72674, by decide⟩,⟨72675, by decide⟩,⟨72676, by decide⟩,⟨72677, by decide⟩,⟨72678, by decide⟩]
def part2 : List (Fin 77381) := [⟨72679, by decide⟩,⟨72680, by decide⟩,⟨72681, by decide⟩,⟨72682, by decide⟩,⟨72683, by decide⟩,⟨72684, by decide⟩,⟨72685, by decide⟩,⟨72686, by decide⟩,⟨72687, by decide⟩,⟨72688, by decide⟩,⟨72689, by decide⟩,⟨72690, by decide⟩,⟨72691, by decide⟩,⟨72692, by decide⟩,⟨72693, by decide⟩,⟨72694, by decide⟩]
def part3 : List (Fin 77381) := [⟨72695, by decide⟩,⟨72696, by decide⟩,⟨72697, by decide⟩,⟨72698, by decide⟩,⟨72699, by decide⟩,⟨72700, by decide⟩,⟨72701, by decide⟩,⟨72702, by decide⟩,⟨72703, by decide⟩,⟨72704, by decide⟩,⟨72705, by decide⟩,⟨72706, by decide⟩,⟨72707, by decide⟩,⟨72708, by decide⟩,⟨72709, by decide⟩,⟨72710, by decide⟩]
def part4 : List (Fin 77381) := [⟨72711, by decide⟩,⟨72712, by decide⟩,⟨72713, by decide⟩,⟨72714, by decide⟩,⟨72715, by decide⟩,⟨72716, by decide⟩,⟨72717, by decide⟩,⟨72718, by decide⟩,⟨72719, by decide⟩,⟨72720, by decide⟩,⟨72721, by decide⟩,⟨72722, by decide⟩,⟨72723, by decide⟩,⟨72724, by decide⟩,⟨72725, by decide⟩,⟨72726, by decide⟩]
def part5 : List (Fin 77381) := [⟨72727, by decide⟩,⟨72728, by decide⟩,⟨72729, by decide⟩,⟨72730, by decide⟩,⟨72731, by decide⟩,⟨72732, by decide⟩,⟨72733, by decide⟩,⟨72734, by decide⟩,⟨72735, by decide⟩,⟨72736, by decide⟩,⟨72737, by decide⟩,⟨72738, by decide⟩,⟨72739, by decide⟩,⟨72740, by decide⟩,⟨72741, by decide⟩,⟨72742, by decide⟩]
def part6 : List (Fin 77381) := [⟨72743, by decide⟩,⟨72744, by decide⟩,⟨72745, by decide⟩,⟨72746, by decide⟩,⟨72747, by decide⟩,⟨72748, by decide⟩,⟨72749, by decide⟩,⟨72750, by decide⟩,⟨72751, by decide⟩,⟨72752, by decide⟩,⟨72753, by decide⟩,⟨72754, by decide⟩,⟨72755, by decide⟩,⟨72756, by decide⟩,⟨72757, by decide⟩,⟨72758, by decide⟩]
def part7 : List (Fin 77381) := [⟨72759, by decide⟩,⟨72760, by decide⟩,⟨72761, by decide⟩,⟨72762, by decide⟩,⟨72763, by decide⟩,⟨72764, by decide⟩,⟨72765, by decide⟩,⟨72766, by decide⟩,⟨72767, by decide⟩,⟨72768, by decide⟩,⟨72769, by decide⟩,⟨72770, by decide⟩,⟨72771, by decide⟩,⟨72772, by decide⟩,⟨72773, by decide⟩,⟨72774, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 72647 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 72647 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N24_72647
