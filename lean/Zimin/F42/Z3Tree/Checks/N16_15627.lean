import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_15627`: IDs 15627 … 15754

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 15627 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_15627
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨15627, by decide⟩,⟨15628, by decide⟩,⟨15629, by decide⟩,⟨15630, by decide⟩,⟨15631, by decide⟩,⟨15632, by decide⟩,⟨15633, by decide⟩,⟨15634, by decide⟩,⟨15635, by decide⟩,⟨15636, by decide⟩,⟨15637, by decide⟩,⟨15638, by decide⟩,⟨15639, by decide⟩,⟨15640, by decide⟩,⟨15641, by decide⟩,⟨15642, by decide⟩]
def part1 : List (Fin 77381) := [⟨15643, by decide⟩,⟨15644, by decide⟩,⟨15645, by decide⟩,⟨15646, by decide⟩,⟨15647, by decide⟩,⟨15648, by decide⟩,⟨15649, by decide⟩,⟨15650, by decide⟩,⟨15651, by decide⟩,⟨15652, by decide⟩,⟨15653, by decide⟩,⟨15654, by decide⟩,⟨15655, by decide⟩,⟨15656, by decide⟩,⟨15657, by decide⟩,⟨15658, by decide⟩]
def part2 : List (Fin 77381) := [⟨15659, by decide⟩,⟨15660, by decide⟩,⟨15661, by decide⟩,⟨15662, by decide⟩,⟨15663, by decide⟩,⟨15664, by decide⟩,⟨15665, by decide⟩,⟨15666, by decide⟩,⟨15667, by decide⟩,⟨15668, by decide⟩,⟨15669, by decide⟩,⟨15670, by decide⟩,⟨15671, by decide⟩,⟨15672, by decide⟩,⟨15673, by decide⟩,⟨15674, by decide⟩]
def part3 : List (Fin 77381) := [⟨15675, by decide⟩,⟨15676, by decide⟩,⟨15677, by decide⟩,⟨15678, by decide⟩,⟨15679, by decide⟩,⟨15680, by decide⟩,⟨15681, by decide⟩,⟨15682, by decide⟩,⟨15683, by decide⟩,⟨15684, by decide⟩,⟨15685, by decide⟩,⟨15686, by decide⟩,⟨15687, by decide⟩,⟨15688, by decide⟩,⟨15689, by decide⟩,⟨15690, by decide⟩]
def part4 : List (Fin 77381) := [⟨15691, by decide⟩,⟨15692, by decide⟩,⟨15693, by decide⟩,⟨15694, by decide⟩,⟨15695, by decide⟩,⟨15696, by decide⟩,⟨15697, by decide⟩,⟨15698, by decide⟩,⟨15699, by decide⟩,⟨15700, by decide⟩,⟨15701, by decide⟩,⟨15702, by decide⟩,⟨15703, by decide⟩,⟨15704, by decide⟩,⟨15705, by decide⟩,⟨15706, by decide⟩]
def part5 : List (Fin 77381) := [⟨15707, by decide⟩,⟨15708, by decide⟩,⟨15709, by decide⟩,⟨15710, by decide⟩,⟨15711, by decide⟩,⟨15712, by decide⟩,⟨15713, by decide⟩,⟨15714, by decide⟩,⟨15715, by decide⟩,⟨15716, by decide⟩,⟨15717, by decide⟩,⟨15718, by decide⟩,⟨15719, by decide⟩,⟨15720, by decide⟩,⟨15721, by decide⟩,⟨15722, by decide⟩]
def part6 : List (Fin 77381) := [⟨15723, by decide⟩,⟨15724, by decide⟩,⟨15725, by decide⟩,⟨15726, by decide⟩,⟨15727, by decide⟩,⟨15728, by decide⟩,⟨15729, by decide⟩,⟨15730, by decide⟩,⟨15731, by decide⟩,⟨15732, by decide⟩,⟨15733, by decide⟩,⟨15734, by decide⟩,⟨15735, by decide⟩,⟨15736, by decide⟩,⟨15737, by decide⟩,⟨15738, by decide⟩]
def part7 : List (Fin 77381) := [⟨15739, by decide⟩,⟨15740, by decide⟩,⟨15741, by decide⟩,⟨15742, by decide⟩,⟨15743, by decide⟩,⟨15744, by decide⟩,⟨15745, by decide⟩,⟨15746, by decide⟩,⟨15747, by decide⟩,⟨15748, by decide⟩,⟨15749, by decide⟩,⟨15750, by decide⟩,⟨15751, by decide⟩,⟨15752, by decide⟩,⟨15753, by decide⟩,⟨15754, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 15627 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 15627 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_15627
