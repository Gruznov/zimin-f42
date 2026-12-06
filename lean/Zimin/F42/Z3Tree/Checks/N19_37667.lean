import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_37667`: IDs 37667 … 37794

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 37667 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_37667
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨37667, by decide⟩,⟨37668, by decide⟩,⟨37669, by decide⟩,⟨37670, by decide⟩,⟨37671, by decide⟩,⟨37672, by decide⟩,⟨37673, by decide⟩,⟨37674, by decide⟩,⟨37675, by decide⟩,⟨37676, by decide⟩,⟨37677, by decide⟩,⟨37678, by decide⟩,⟨37679, by decide⟩,⟨37680, by decide⟩,⟨37681, by decide⟩,⟨37682, by decide⟩]
def part1 : List (Fin 77381) := [⟨37683, by decide⟩,⟨37684, by decide⟩,⟨37685, by decide⟩,⟨37686, by decide⟩,⟨37687, by decide⟩,⟨37688, by decide⟩,⟨37689, by decide⟩,⟨37690, by decide⟩,⟨37691, by decide⟩,⟨37692, by decide⟩,⟨37693, by decide⟩,⟨37694, by decide⟩,⟨37695, by decide⟩,⟨37696, by decide⟩,⟨37697, by decide⟩,⟨37698, by decide⟩]
def part2 : List (Fin 77381) := [⟨37699, by decide⟩,⟨37700, by decide⟩,⟨37701, by decide⟩,⟨37702, by decide⟩,⟨37703, by decide⟩,⟨37704, by decide⟩,⟨37705, by decide⟩,⟨37706, by decide⟩,⟨37707, by decide⟩,⟨37708, by decide⟩,⟨37709, by decide⟩,⟨37710, by decide⟩,⟨37711, by decide⟩,⟨37712, by decide⟩,⟨37713, by decide⟩,⟨37714, by decide⟩]
def part3 : List (Fin 77381) := [⟨37715, by decide⟩,⟨37716, by decide⟩,⟨37717, by decide⟩,⟨37718, by decide⟩,⟨37719, by decide⟩,⟨37720, by decide⟩,⟨37721, by decide⟩,⟨37722, by decide⟩,⟨37723, by decide⟩,⟨37724, by decide⟩,⟨37725, by decide⟩,⟨37726, by decide⟩,⟨37727, by decide⟩,⟨37728, by decide⟩,⟨37729, by decide⟩,⟨37730, by decide⟩]
def part4 : List (Fin 77381) := [⟨37731, by decide⟩,⟨37732, by decide⟩,⟨37733, by decide⟩,⟨37734, by decide⟩,⟨37735, by decide⟩,⟨37736, by decide⟩,⟨37737, by decide⟩,⟨37738, by decide⟩,⟨37739, by decide⟩,⟨37740, by decide⟩,⟨37741, by decide⟩,⟨37742, by decide⟩,⟨37743, by decide⟩,⟨37744, by decide⟩,⟨37745, by decide⟩,⟨37746, by decide⟩]
def part5 : List (Fin 77381) := [⟨37747, by decide⟩,⟨37748, by decide⟩,⟨37749, by decide⟩,⟨37750, by decide⟩,⟨37751, by decide⟩,⟨37752, by decide⟩,⟨37753, by decide⟩,⟨37754, by decide⟩,⟨37755, by decide⟩,⟨37756, by decide⟩,⟨37757, by decide⟩,⟨37758, by decide⟩,⟨37759, by decide⟩,⟨37760, by decide⟩,⟨37761, by decide⟩,⟨37762, by decide⟩]
def part6 : List (Fin 77381) := [⟨37763, by decide⟩,⟨37764, by decide⟩,⟨37765, by decide⟩,⟨37766, by decide⟩,⟨37767, by decide⟩,⟨37768, by decide⟩,⟨37769, by decide⟩,⟨37770, by decide⟩,⟨37771, by decide⟩,⟨37772, by decide⟩,⟨37773, by decide⟩,⟨37774, by decide⟩,⟨37775, by decide⟩,⟨37776, by decide⟩,⟨37777, by decide⟩,⟨37778, by decide⟩]
def part7 : List (Fin 77381) := [⟨37779, by decide⟩,⟨37780, by decide⟩,⟨37781, by decide⟩,⟨37782, by decide⟩,⟨37783, by decide⟩,⟨37784, by decide⟩,⟨37785, by decide⟩,⟨37786, by decide⟩,⟨37787, by decide⟩,⟨37788, by decide⟩,⟨37789, by decide⟩,⟨37790, by decide⟩,⟨37791, by decide⟩,⟨37792, by decide⟩,⟨37793, by decide⟩,⟨37794, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 37667 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 37667 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_37667
