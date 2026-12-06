import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_20747`: IDs 20747 … 20874

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 20747 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_20747
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨20747, by decide⟩,⟨20748, by decide⟩,⟨20749, by decide⟩,⟨20750, by decide⟩,⟨20751, by decide⟩,⟨20752, by decide⟩,⟨20753, by decide⟩,⟨20754, by decide⟩,⟨20755, by decide⟩,⟨20756, by decide⟩,⟨20757, by decide⟩,⟨20758, by decide⟩,⟨20759, by decide⟩,⟨20760, by decide⟩,⟨20761, by decide⟩,⟨20762, by decide⟩]
def part1 : List (Fin 77381) := [⟨20763, by decide⟩,⟨20764, by decide⟩,⟨20765, by decide⟩,⟨20766, by decide⟩,⟨20767, by decide⟩,⟨20768, by decide⟩,⟨20769, by decide⟩,⟨20770, by decide⟩,⟨20771, by decide⟩,⟨20772, by decide⟩,⟨20773, by decide⟩,⟨20774, by decide⟩,⟨20775, by decide⟩,⟨20776, by decide⟩,⟨20777, by decide⟩,⟨20778, by decide⟩]
def part2 : List (Fin 77381) := [⟨20779, by decide⟩,⟨20780, by decide⟩,⟨20781, by decide⟩,⟨20782, by decide⟩,⟨20783, by decide⟩,⟨20784, by decide⟩,⟨20785, by decide⟩,⟨20786, by decide⟩,⟨20787, by decide⟩,⟨20788, by decide⟩,⟨20789, by decide⟩,⟨20790, by decide⟩,⟨20791, by decide⟩,⟨20792, by decide⟩,⟨20793, by decide⟩,⟨20794, by decide⟩]
def part3 : List (Fin 77381) := [⟨20795, by decide⟩,⟨20796, by decide⟩,⟨20797, by decide⟩,⟨20798, by decide⟩,⟨20799, by decide⟩,⟨20800, by decide⟩,⟨20801, by decide⟩,⟨20802, by decide⟩,⟨20803, by decide⟩,⟨20804, by decide⟩,⟨20805, by decide⟩,⟨20806, by decide⟩,⟨20807, by decide⟩,⟨20808, by decide⟩,⟨20809, by decide⟩,⟨20810, by decide⟩]
def part4 : List (Fin 77381) := [⟨20811, by decide⟩,⟨20812, by decide⟩,⟨20813, by decide⟩,⟨20814, by decide⟩,⟨20815, by decide⟩,⟨20816, by decide⟩,⟨20817, by decide⟩,⟨20818, by decide⟩,⟨20819, by decide⟩,⟨20820, by decide⟩,⟨20821, by decide⟩,⟨20822, by decide⟩,⟨20823, by decide⟩,⟨20824, by decide⟩,⟨20825, by decide⟩,⟨20826, by decide⟩]
def part5 : List (Fin 77381) := [⟨20827, by decide⟩,⟨20828, by decide⟩,⟨20829, by decide⟩,⟨20830, by decide⟩,⟨20831, by decide⟩,⟨20832, by decide⟩,⟨20833, by decide⟩,⟨20834, by decide⟩,⟨20835, by decide⟩,⟨20836, by decide⟩,⟨20837, by decide⟩,⟨20838, by decide⟩,⟨20839, by decide⟩,⟨20840, by decide⟩,⟨20841, by decide⟩,⟨20842, by decide⟩]
def part6 : List (Fin 77381) := [⟨20843, by decide⟩,⟨20844, by decide⟩,⟨20845, by decide⟩,⟨20846, by decide⟩,⟨20847, by decide⟩,⟨20848, by decide⟩,⟨20849, by decide⟩,⟨20850, by decide⟩,⟨20851, by decide⟩,⟨20852, by decide⟩,⟨20853, by decide⟩,⟨20854, by decide⟩,⟨20855, by decide⟩,⟨20856, by decide⟩,⟨20857, by decide⟩,⟨20858, by decide⟩]
def part7 : List (Fin 77381) := [⟨20859, by decide⟩,⟨20860, by decide⟩,⟨20861, by decide⟩,⟨20862, by decide⟩,⟨20863, by decide⟩,⟨20864, by decide⟩,⟨20865, by decide⟩,⟨20866, by decide⟩,⟨20867, by decide⟩,⟨20868, by decide⟩,⟨20869, by decide⟩,⟨20870, by decide⟩,⟨20871, by decide⟩,⟨20872, by decide⟩,⟨20873, by decide⟩,⟨20874, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 20747 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 20747 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_20747
