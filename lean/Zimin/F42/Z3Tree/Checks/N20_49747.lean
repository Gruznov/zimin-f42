import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_49747`: IDs 49747 … 49874

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 49747 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_49747
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨49747, by decide⟩,⟨49748, by decide⟩,⟨49749, by decide⟩,⟨49750, by decide⟩,⟨49751, by decide⟩,⟨49752, by decide⟩,⟨49753, by decide⟩,⟨49754, by decide⟩,⟨49755, by decide⟩,⟨49756, by decide⟩,⟨49757, by decide⟩,⟨49758, by decide⟩,⟨49759, by decide⟩,⟨49760, by decide⟩,⟨49761, by decide⟩,⟨49762, by decide⟩]
def part1 : List (Fin 77381) := [⟨49763, by decide⟩,⟨49764, by decide⟩,⟨49765, by decide⟩,⟨49766, by decide⟩,⟨49767, by decide⟩,⟨49768, by decide⟩,⟨49769, by decide⟩,⟨49770, by decide⟩,⟨49771, by decide⟩,⟨49772, by decide⟩,⟨49773, by decide⟩,⟨49774, by decide⟩,⟨49775, by decide⟩,⟨49776, by decide⟩,⟨49777, by decide⟩,⟨49778, by decide⟩]
def part2 : List (Fin 77381) := [⟨49779, by decide⟩,⟨49780, by decide⟩,⟨49781, by decide⟩,⟨49782, by decide⟩,⟨49783, by decide⟩,⟨49784, by decide⟩,⟨49785, by decide⟩,⟨49786, by decide⟩,⟨49787, by decide⟩,⟨49788, by decide⟩,⟨49789, by decide⟩,⟨49790, by decide⟩,⟨49791, by decide⟩,⟨49792, by decide⟩,⟨49793, by decide⟩,⟨49794, by decide⟩]
def part3 : List (Fin 77381) := [⟨49795, by decide⟩,⟨49796, by decide⟩,⟨49797, by decide⟩,⟨49798, by decide⟩,⟨49799, by decide⟩,⟨49800, by decide⟩,⟨49801, by decide⟩,⟨49802, by decide⟩,⟨49803, by decide⟩,⟨49804, by decide⟩,⟨49805, by decide⟩,⟨49806, by decide⟩,⟨49807, by decide⟩,⟨49808, by decide⟩,⟨49809, by decide⟩,⟨49810, by decide⟩]
def part4 : List (Fin 77381) := [⟨49811, by decide⟩,⟨49812, by decide⟩,⟨49813, by decide⟩,⟨49814, by decide⟩,⟨49815, by decide⟩,⟨49816, by decide⟩,⟨49817, by decide⟩,⟨49818, by decide⟩,⟨49819, by decide⟩,⟨49820, by decide⟩,⟨49821, by decide⟩,⟨49822, by decide⟩,⟨49823, by decide⟩,⟨49824, by decide⟩,⟨49825, by decide⟩,⟨49826, by decide⟩]
def part5 : List (Fin 77381) := [⟨49827, by decide⟩,⟨49828, by decide⟩,⟨49829, by decide⟩,⟨49830, by decide⟩,⟨49831, by decide⟩,⟨49832, by decide⟩,⟨49833, by decide⟩,⟨49834, by decide⟩,⟨49835, by decide⟩,⟨49836, by decide⟩,⟨49837, by decide⟩,⟨49838, by decide⟩,⟨49839, by decide⟩,⟨49840, by decide⟩,⟨49841, by decide⟩,⟨49842, by decide⟩]
def part6 : List (Fin 77381) := [⟨49843, by decide⟩,⟨49844, by decide⟩,⟨49845, by decide⟩,⟨49846, by decide⟩,⟨49847, by decide⟩,⟨49848, by decide⟩,⟨49849, by decide⟩,⟨49850, by decide⟩,⟨49851, by decide⟩,⟨49852, by decide⟩,⟨49853, by decide⟩,⟨49854, by decide⟩,⟨49855, by decide⟩,⟨49856, by decide⟩,⟨49857, by decide⟩,⟨49858, by decide⟩]
def part7 : List (Fin 77381) := [⟨49859, by decide⟩,⟨49860, by decide⟩,⟨49861, by decide⟩,⟨49862, by decide⟩,⟨49863, by decide⟩,⟨49864, by decide⟩,⟨49865, by decide⟩,⟨49866, by decide⟩,⟨49867, by decide⟩,⟨49868, by decide⟩,⟨49869, by decide⟩,⟨49870, by decide⟩,⟨49871, by decide⟩,⟨49872, by decide⟩,⟨49873, by decide⟩,⟨49874, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 49747 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 49747 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_49747
