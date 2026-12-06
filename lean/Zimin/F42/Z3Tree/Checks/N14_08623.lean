import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_08623`: IDs 8623 … 8750

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 8623 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_08623
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨8623, by decide⟩,⟨8624, by decide⟩,⟨8625, by decide⟩,⟨8626, by decide⟩,⟨8627, by decide⟩,⟨8628, by decide⟩,⟨8629, by decide⟩,⟨8630, by decide⟩,⟨8631, by decide⟩,⟨8632, by decide⟩,⟨8633, by decide⟩,⟨8634, by decide⟩,⟨8635, by decide⟩,⟨8636, by decide⟩,⟨8637, by decide⟩,⟨8638, by decide⟩]
def part1 : List (Fin 77381) := [⟨8639, by decide⟩,⟨8640, by decide⟩,⟨8641, by decide⟩,⟨8642, by decide⟩,⟨8643, by decide⟩,⟨8644, by decide⟩,⟨8645, by decide⟩,⟨8646, by decide⟩,⟨8647, by decide⟩,⟨8648, by decide⟩,⟨8649, by decide⟩,⟨8650, by decide⟩,⟨8651, by decide⟩,⟨8652, by decide⟩,⟨8653, by decide⟩,⟨8654, by decide⟩]
def part2 : List (Fin 77381) := [⟨8655, by decide⟩,⟨8656, by decide⟩,⟨8657, by decide⟩,⟨8658, by decide⟩,⟨8659, by decide⟩,⟨8660, by decide⟩,⟨8661, by decide⟩,⟨8662, by decide⟩,⟨8663, by decide⟩,⟨8664, by decide⟩,⟨8665, by decide⟩,⟨8666, by decide⟩,⟨8667, by decide⟩,⟨8668, by decide⟩,⟨8669, by decide⟩,⟨8670, by decide⟩]
def part3 : List (Fin 77381) := [⟨8671, by decide⟩,⟨8672, by decide⟩,⟨8673, by decide⟩,⟨8674, by decide⟩,⟨8675, by decide⟩,⟨8676, by decide⟩,⟨8677, by decide⟩,⟨8678, by decide⟩,⟨8679, by decide⟩,⟨8680, by decide⟩,⟨8681, by decide⟩,⟨8682, by decide⟩,⟨8683, by decide⟩,⟨8684, by decide⟩,⟨8685, by decide⟩,⟨8686, by decide⟩]
def part4 : List (Fin 77381) := [⟨8687, by decide⟩,⟨8688, by decide⟩,⟨8689, by decide⟩,⟨8690, by decide⟩,⟨8691, by decide⟩,⟨8692, by decide⟩,⟨8693, by decide⟩,⟨8694, by decide⟩,⟨8695, by decide⟩,⟨8696, by decide⟩,⟨8697, by decide⟩,⟨8698, by decide⟩,⟨8699, by decide⟩,⟨8700, by decide⟩,⟨8701, by decide⟩,⟨8702, by decide⟩]
def part5 : List (Fin 77381) := [⟨8703, by decide⟩,⟨8704, by decide⟩,⟨8705, by decide⟩,⟨8706, by decide⟩,⟨8707, by decide⟩,⟨8708, by decide⟩,⟨8709, by decide⟩,⟨8710, by decide⟩,⟨8711, by decide⟩,⟨8712, by decide⟩,⟨8713, by decide⟩,⟨8714, by decide⟩,⟨8715, by decide⟩,⟨8716, by decide⟩,⟨8717, by decide⟩,⟨8718, by decide⟩]
def part6 : List (Fin 77381) := [⟨8719, by decide⟩,⟨8720, by decide⟩,⟨8721, by decide⟩,⟨8722, by decide⟩,⟨8723, by decide⟩,⟨8724, by decide⟩,⟨8725, by decide⟩,⟨8726, by decide⟩,⟨8727, by decide⟩,⟨8728, by decide⟩,⟨8729, by decide⟩,⟨8730, by decide⟩,⟨8731, by decide⟩,⟨8732, by decide⟩,⟨8733, by decide⟩,⟨8734, by decide⟩]
def part7 : List (Fin 77381) := [⟨8735, by decide⟩,⟨8736, by decide⟩,⟨8737, by decide⟩,⟨8738, by decide⟩,⟨8739, by decide⟩,⟨8740, by decide⟩,⟨8741, by decide⟩,⟨8742, by decide⟩,⟨8743, by decide⟩,⟨8744, by decide⟩,⟨8745, by decide⟩,⟨8746, by decide⟩,⟨8747, by decide⟩,⟨8748, by decide⟩,⟨8749, by decide⟩,⟨8750, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 8623 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 8623 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_08623
