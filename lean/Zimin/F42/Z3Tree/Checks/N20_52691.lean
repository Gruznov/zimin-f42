import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_52691`: IDs 52691 … 52818

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 52691 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_52691
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨52691, by decide⟩,⟨52692, by decide⟩,⟨52693, by decide⟩,⟨52694, by decide⟩,⟨52695, by decide⟩,⟨52696, by decide⟩,⟨52697, by decide⟩,⟨52698, by decide⟩,⟨52699, by decide⟩,⟨52700, by decide⟩,⟨52701, by decide⟩,⟨52702, by decide⟩,⟨52703, by decide⟩,⟨52704, by decide⟩,⟨52705, by decide⟩,⟨52706, by decide⟩]
def part1 : List (Fin 77381) := [⟨52707, by decide⟩,⟨52708, by decide⟩,⟨52709, by decide⟩,⟨52710, by decide⟩,⟨52711, by decide⟩,⟨52712, by decide⟩,⟨52713, by decide⟩,⟨52714, by decide⟩,⟨52715, by decide⟩,⟨52716, by decide⟩,⟨52717, by decide⟩,⟨52718, by decide⟩,⟨52719, by decide⟩,⟨52720, by decide⟩,⟨52721, by decide⟩,⟨52722, by decide⟩]
def part2 : List (Fin 77381) := [⟨52723, by decide⟩,⟨52724, by decide⟩,⟨52725, by decide⟩,⟨52726, by decide⟩,⟨52727, by decide⟩,⟨52728, by decide⟩,⟨52729, by decide⟩,⟨52730, by decide⟩,⟨52731, by decide⟩,⟨52732, by decide⟩,⟨52733, by decide⟩,⟨52734, by decide⟩,⟨52735, by decide⟩,⟨52736, by decide⟩,⟨52737, by decide⟩,⟨52738, by decide⟩]
def part3 : List (Fin 77381) := [⟨52739, by decide⟩,⟨52740, by decide⟩,⟨52741, by decide⟩,⟨52742, by decide⟩,⟨52743, by decide⟩,⟨52744, by decide⟩,⟨52745, by decide⟩,⟨52746, by decide⟩,⟨52747, by decide⟩,⟨52748, by decide⟩,⟨52749, by decide⟩,⟨52750, by decide⟩,⟨52751, by decide⟩,⟨52752, by decide⟩,⟨52753, by decide⟩,⟨52754, by decide⟩]
def part4 : List (Fin 77381) := [⟨52755, by decide⟩,⟨52756, by decide⟩,⟨52757, by decide⟩,⟨52758, by decide⟩,⟨52759, by decide⟩,⟨52760, by decide⟩,⟨52761, by decide⟩,⟨52762, by decide⟩,⟨52763, by decide⟩,⟨52764, by decide⟩,⟨52765, by decide⟩,⟨52766, by decide⟩,⟨52767, by decide⟩,⟨52768, by decide⟩,⟨52769, by decide⟩,⟨52770, by decide⟩]
def part5 : List (Fin 77381) := [⟨52771, by decide⟩,⟨52772, by decide⟩,⟨52773, by decide⟩,⟨52774, by decide⟩,⟨52775, by decide⟩,⟨52776, by decide⟩,⟨52777, by decide⟩,⟨52778, by decide⟩,⟨52779, by decide⟩,⟨52780, by decide⟩,⟨52781, by decide⟩,⟨52782, by decide⟩,⟨52783, by decide⟩,⟨52784, by decide⟩,⟨52785, by decide⟩,⟨52786, by decide⟩]
def part6 : List (Fin 77381) := [⟨52787, by decide⟩,⟨52788, by decide⟩,⟨52789, by decide⟩,⟨52790, by decide⟩,⟨52791, by decide⟩,⟨52792, by decide⟩,⟨52793, by decide⟩,⟨52794, by decide⟩,⟨52795, by decide⟩,⟨52796, by decide⟩,⟨52797, by decide⟩,⟨52798, by decide⟩,⟨52799, by decide⟩,⟨52800, by decide⟩,⟨52801, by decide⟩,⟨52802, by decide⟩]
def part7 : List (Fin 77381) := [⟨52803, by decide⟩,⟨52804, by decide⟩,⟨52805, by decide⟩,⟨52806, by decide⟩,⟨52807, by decide⟩,⟨52808, by decide⟩,⟨52809, by decide⟩,⟨52810, by decide⟩,⟨52811, by decide⟩,⟨52812, by decide⟩,⟨52813, by decide⟩,⟨52814, by decide⟩,⟨52815, by decide⟩,⟨52816, by decide⟩,⟨52817, by decide⟩,⟨52818, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 52691 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 52691 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_52691
