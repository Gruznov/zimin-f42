import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_09647`: IDs 9647 … 9774

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 9647 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_09647
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨9647, by decide⟩,⟨9648, by decide⟩,⟨9649, by decide⟩,⟨9650, by decide⟩,⟨9651, by decide⟩,⟨9652, by decide⟩,⟨9653, by decide⟩,⟨9654, by decide⟩,⟨9655, by decide⟩,⟨9656, by decide⟩,⟨9657, by decide⟩,⟨9658, by decide⟩,⟨9659, by decide⟩,⟨9660, by decide⟩,⟨9661, by decide⟩,⟨9662, by decide⟩]
def part1 : List (Fin 77381) := [⟨9663, by decide⟩,⟨9664, by decide⟩,⟨9665, by decide⟩,⟨9666, by decide⟩,⟨9667, by decide⟩,⟨9668, by decide⟩,⟨9669, by decide⟩,⟨9670, by decide⟩,⟨9671, by decide⟩,⟨9672, by decide⟩,⟨9673, by decide⟩,⟨9674, by decide⟩,⟨9675, by decide⟩,⟨9676, by decide⟩,⟨9677, by decide⟩,⟨9678, by decide⟩]
def part2 : List (Fin 77381) := [⟨9679, by decide⟩,⟨9680, by decide⟩,⟨9681, by decide⟩,⟨9682, by decide⟩,⟨9683, by decide⟩,⟨9684, by decide⟩,⟨9685, by decide⟩,⟨9686, by decide⟩,⟨9687, by decide⟩,⟨9688, by decide⟩,⟨9689, by decide⟩,⟨9690, by decide⟩,⟨9691, by decide⟩,⟨9692, by decide⟩,⟨9693, by decide⟩,⟨9694, by decide⟩]
def part3 : List (Fin 77381) := [⟨9695, by decide⟩,⟨9696, by decide⟩,⟨9697, by decide⟩,⟨9698, by decide⟩,⟨9699, by decide⟩,⟨9700, by decide⟩,⟨9701, by decide⟩,⟨9702, by decide⟩,⟨9703, by decide⟩,⟨9704, by decide⟩,⟨9705, by decide⟩,⟨9706, by decide⟩,⟨9707, by decide⟩,⟨9708, by decide⟩,⟨9709, by decide⟩,⟨9710, by decide⟩]
def part4 : List (Fin 77381) := [⟨9711, by decide⟩,⟨9712, by decide⟩,⟨9713, by decide⟩,⟨9714, by decide⟩,⟨9715, by decide⟩,⟨9716, by decide⟩,⟨9717, by decide⟩,⟨9718, by decide⟩,⟨9719, by decide⟩,⟨9720, by decide⟩,⟨9721, by decide⟩,⟨9722, by decide⟩,⟨9723, by decide⟩,⟨9724, by decide⟩,⟨9725, by decide⟩,⟨9726, by decide⟩]
def part5 : List (Fin 77381) := [⟨9727, by decide⟩,⟨9728, by decide⟩,⟨9729, by decide⟩,⟨9730, by decide⟩,⟨9731, by decide⟩,⟨9732, by decide⟩,⟨9733, by decide⟩,⟨9734, by decide⟩,⟨9735, by decide⟩,⟨9736, by decide⟩,⟨9737, by decide⟩,⟨9738, by decide⟩,⟨9739, by decide⟩,⟨9740, by decide⟩,⟨9741, by decide⟩,⟨9742, by decide⟩]
def part6 : List (Fin 77381) := [⟨9743, by decide⟩,⟨9744, by decide⟩,⟨9745, by decide⟩,⟨9746, by decide⟩,⟨9747, by decide⟩,⟨9748, by decide⟩,⟨9749, by decide⟩,⟨9750, by decide⟩,⟨9751, by decide⟩,⟨9752, by decide⟩,⟨9753, by decide⟩,⟨9754, by decide⟩,⟨9755, by decide⟩,⟨9756, by decide⟩,⟨9757, by decide⟩,⟨9758, by decide⟩]
def part7 : List (Fin 77381) := [⟨9759, by decide⟩,⟨9760, by decide⟩,⟨9761, by decide⟩,⟨9762, by decide⟩,⟨9763, by decide⟩,⟨9764, by decide⟩,⟨9765, by decide⟩,⟨9766, by decide⟩,⟨9767, by decide⟩,⟨9768, by decide⟩,⟨9769, by decide⟩,⟨9770, by decide⟩,⟨9771, by decide⟩,⟨9772, by decide⟩,⟨9773, by decide⟩,⟨9774, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 9647 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 9647 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_09647
