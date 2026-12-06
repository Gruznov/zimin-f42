import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_42659`: IDs 42659 … 42786

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 42659 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_42659
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨42659, by decide⟩,⟨42660, by decide⟩,⟨42661, by decide⟩,⟨42662, by decide⟩,⟨42663, by decide⟩,⟨42664, by decide⟩,⟨42665, by decide⟩,⟨42666, by decide⟩,⟨42667, by decide⟩,⟨42668, by decide⟩,⟨42669, by decide⟩,⟨42670, by decide⟩,⟨42671, by decide⟩,⟨42672, by decide⟩,⟨42673, by decide⟩,⟨42674, by decide⟩]
def part1 : List (Fin 77381) := [⟨42675, by decide⟩,⟨42676, by decide⟩,⟨42677, by decide⟩,⟨42678, by decide⟩,⟨42679, by decide⟩,⟨42680, by decide⟩,⟨42681, by decide⟩,⟨42682, by decide⟩,⟨42683, by decide⟩,⟨42684, by decide⟩,⟨42685, by decide⟩,⟨42686, by decide⟩,⟨42687, by decide⟩,⟨42688, by decide⟩,⟨42689, by decide⟩,⟨42690, by decide⟩]
def part2 : List (Fin 77381) := [⟨42691, by decide⟩,⟨42692, by decide⟩,⟨42693, by decide⟩,⟨42694, by decide⟩,⟨42695, by decide⟩,⟨42696, by decide⟩,⟨42697, by decide⟩,⟨42698, by decide⟩,⟨42699, by decide⟩,⟨42700, by decide⟩,⟨42701, by decide⟩,⟨42702, by decide⟩,⟨42703, by decide⟩,⟨42704, by decide⟩,⟨42705, by decide⟩,⟨42706, by decide⟩]
def part3 : List (Fin 77381) := [⟨42707, by decide⟩,⟨42708, by decide⟩,⟨42709, by decide⟩,⟨42710, by decide⟩,⟨42711, by decide⟩,⟨42712, by decide⟩,⟨42713, by decide⟩,⟨42714, by decide⟩,⟨42715, by decide⟩,⟨42716, by decide⟩,⟨42717, by decide⟩,⟨42718, by decide⟩,⟨42719, by decide⟩,⟨42720, by decide⟩,⟨42721, by decide⟩,⟨42722, by decide⟩]
def part4 : List (Fin 77381) := [⟨42723, by decide⟩,⟨42724, by decide⟩,⟨42725, by decide⟩,⟨42726, by decide⟩,⟨42727, by decide⟩,⟨42728, by decide⟩,⟨42729, by decide⟩,⟨42730, by decide⟩,⟨42731, by decide⟩,⟨42732, by decide⟩,⟨42733, by decide⟩,⟨42734, by decide⟩,⟨42735, by decide⟩,⟨42736, by decide⟩,⟨42737, by decide⟩,⟨42738, by decide⟩]
def part5 : List (Fin 77381) := [⟨42739, by decide⟩,⟨42740, by decide⟩,⟨42741, by decide⟩,⟨42742, by decide⟩,⟨42743, by decide⟩,⟨42744, by decide⟩,⟨42745, by decide⟩,⟨42746, by decide⟩,⟨42747, by decide⟩,⟨42748, by decide⟩,⟨42749, by decide⟩,⟨42750, by decide⟩,⟨42751, by decide⟩,⟨42752, by decide⟩,⟨42753, by decide⟩,⟨42754, by decide⟩]
def part6 : List (Fin 77381) := [⟨42755, by decide⟩,⟨42756, by decide⟩,⟨42757, by decide⟩,⟨42758, by decide⟩,⟨42759, by decide⟩,⟨42760, by decide⟩,⟨42761, by decide⟩,⟨42762, by decide⟩,⟨42763, by decide⟩,⟨42764, by decide⟩,⟨42765, by decide⟩,⟨42766, by decide⟩,⟨42767, by decide⟩,⟨42768, by decide⟩,⟨42769, by decide⟩,⟨42770, by decide⟩]
def part7 : List (Fin 77381) := [⟨42771, by decide⟩,⟨42772, by decide⟩,⟨42773, by decide⟩,⟨42774, by decide⟩,⟨42775, by decide⟩,⟨42776, by decide⟩,⟨42777, by decide⟩,⟨42778, by decide⟩,⟨42779, by decide⟩,⟨42780, by decide⟩,⟨42781, by decide⟩,⟨42782, by decide⟩,⟨42783, by decide⟩,⟨42784, by decide⟩,⟨42785, by decide⟩,⟨42786, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 42659 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 42659 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_42659
