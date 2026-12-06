import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71643`: IDs 71643 … 71770

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71643 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71643
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71643, by decide⟩,⟨71644, by decide⟩,⟨71645, by decide⟩,⟨71646, by decide⟩,⟨71647, by decide⟩,⟨71648, by decide⟩,⟨71649, by decide⟩,⟨71650, by decide⟩,⟨71651, by decide⟩,⟨71652, by decide⟩,⟨71653, by decide⟩,⟨71654, by decide⟩,⟨71655, by decide⟩,⟨71656, by decide⟩,⟨71657, by decide⟩,⟨71658, by decide⟩]
def part1 : List (Fin 77381) := [⟨71659, by decide⟩,⟨71660, by decide⟩,⟨71661, by decide⟩,⟨71662, by decide⟩,⟨71663, by decide⟩,⟨71664, by decide⟩,⟨71665, by decide⟩,⟨71666, by decide⟩,⟨71667, by decide⟩,⟨71668, by decide⟩,⟨71669, by decide⟩,⟨71670, by decide⟩,⟨71671, by decide⟩,⟨71672, by decide⟩,⟨71673, by decide⟩,⟨71674, by decide⟩]
def part2 : List (Fin 77381) := [⟨71675, by decide⟩,⟨71676, by decide⟩,⟨71677, by decide⟩,⟨71678, by decide⟩,⟨71679, by decide⟩,⟨71680, by decide⟩,⟨71681, by decide⟩,⟨71682, by decide⟩,⟨71683, by decide⟩,⟨71684, by decide⟩,⟨71685, by decide⟩,⟨71686, by decide⟩,⟨71687, by decide⟩,⟨71688, by decide⟩,⟨71689, by decide⟩,⟨71690, by decide⟩]
def part3 : List (Fin 77381) := [⟨71691, by decide⟩,⟨71692, by decide⟩,⟨71693, by decide⟩,⟨71694, by decide⟩,⟨71695, by decide⟩,⟨71696, by decide⟩,⟨71697, by decide⟩,⟨71698, by decide⟩,⟨71699, by decide⟩,⟨71700, by decide⟩,⟨71701, by decide⟩,⟨71702, by decide⟩,⟨71703, by decide⟩,⟨71704, by decide⟩,⟨71705, by decide⟩,⟨71706, by decide⟩]
def part4 : List (Fin 77381) := [⟨71707, by decide⟩,⟨71708, by decide⟩,⟨71709, by decide⟩,⟨71710, by decide⟩,⟨71711, by decide⟩,⟨71712, by decide⟩,⟨71713, by decide⟩,⟨71714, by decide⟩,⟨71715, by decide⟩,⟨71716, by decide⟩,⟨71717, by decide⟩,⟨71718, by decide⟩,⟨71719, by decide⟩,⟨71720, by decide⟩,⟨71721, by decide⟩,⟨71722, by decide⟩]
def part5 : List (Fin 77381) := [⟨71723, by decide⟩,⟨71724, by decide⟩,⟨71725, by decide⟩,⟨71726, by decide⟩,⟨71727, by decide⟩,⟨71728, by decide⟩,⟨71729, by decide⟩,⟨71730, by decide⟩,⟨71731, by decide⟩,⟨71732, by decide⟩,⟨71733, by decide⟩,⟨71734, by decide⟩,⟨71735, by decide⟩,⟨71736, by decide⟩,⟨71737, by decide⟩,⟨71738, by decide⟩]
def part6 : List (Fin 77381) := [⟨71739, by decide⟩,⟨71740, by decide⟩,⟨71741, by decide⟩,⟨71742, by decide⟩,⟨71743, by decide⟩,⟨71744, by decide⟩,⟨71745, by decide⟩,⟨71746, by decide⟩,⟨71747, by decide⟩,⟨71748, by decide⟩,⟨71749, by decide⟩,⟨71750, by decide⟩,⟨71751, by decide⟩,⟨71752, by decide⟩,⟨71753, by decide⟩,⟨71754, by decide⟩]
def part7 : List (Fin 77381) := [⟨71755, by decide⟩,⟨71756, by decide⟩,⟨71757, by decide⟩,⟨71758, by decide⟩,⟨71759, by decide⟩,⟨71760, by decide⟩,⟨71761, by decide⟩,⟨71762, by decide⟩,⟨71763, by decide⟩,⟨71764, by decide⟩,⟨71765, by decide⟩,⟨71766, by decide⟩,⟨71767, by decide⟩,⟨71768, by decide⟩,⟨71769, by decide⟩,⟨71770, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71643 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71643 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71643
