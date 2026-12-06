import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55707`: IDs 55707 … 55834

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55707 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55707
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55707, by decide⟩,⟨55708, by decide⟩,⟨55709, by decide⟩,⟨55710, by decide⟩,⟨55711, by decide⟩,⟨55712, by decide⟩,⟨55713, by decide⟩,⟨55714, by decide⟩,⟨55715, by decide⟩,⟨55716, by decide⟩,⟨55717, by decide⟩,⟨55718, by decide⟩,⟨55719, by decide⟩,⟨55720, by decide⟩,⟨55721, by decide⟩,⟨55722, by decide⟩]
def part1 : List (Fin 77381) := [⟨55723, by decide⟩,⟨55724, by decide⟩,⟨55725, by decide⟩,⟨55726, by decide⟩,⟨55727, by decide⟩,⟨55728, by decide⟩,⟨55729, by decide⟩,⟨55730, by decide⟩,⟨55731, by decide⟩,⟨55732, by decide⟩,⟨55733, by decide⟩,⟨55734, by decide⟩,⟨55735, by decide⟩,⟨55736, by decide⟩,⟨55737, by decide⟩,⟨55738, by decide⟩]
def part2 : List (Fin 77381) := [⟨55739, by decide⟩,⟨55740, by decide⟩,⟨55741, by decide⟩,⟨55742, by decide⟩,⟨55743, by decide⟩,⟨55744, by decide⟩,⟨55745, by decide⟩,⟨55746, by decide⟩,⟨55747, by decide⟩,⟨55748, by decide⟩,⟨55749, by decide⟩,⟨55750, by decide⟩,⟨55751, by decide⟩,⟨55752, by decide⟩,⟨55753, by decide⟩,⟨55754, by decide⟩]
def part3 : List (Fin 77381) := [⟨55755, by decide⟩,⟨55756, by decide⟩,⟨55757, by decide⟩,⟨55758, by decide⟩,⟨55759, by decide⟩,⟨55760, by decide⟩,⟨55761, by decide⟩,⟨55762, by decide⟩,⟨55763, by decide⟩,⟨55764, by decide⟩,⟨55765, by decide⟩,⟨55766, by decide⟩,⟨55767, by decide⟩,⟨55768, by decide⟩,⟨55769, by decide⟩,⟨55770, by decide⟩]
def part4 : List (Fin 77381) := [⟨55771, by decide⟩,⟨55772, by decide⟩,⟨55773, by decide⟩,⟨55774, by decide⟩,⟨55775, by decide⟩,⟨55776, by decide⟩,⟨55777, by decide⟩,⟨55778, by decide⟩,⟨55779, by decide⟩,⟨55780, by decide⟩,⟨55781, by decide⟩,⟨55782, by decide⟩,⟨55783, by decide⟩,⟨55784, by decide⟩,⟨55785, by decide⟩,⟨55786, by decide⟩]
def part5 : List (Fin 77381) := [⟨55787, by decide⟩,⟨55788, by decide⟩,⟨55789, by decide⟩,⟨55790, by decide⟩,⟨55791, by decide⟩,⟨55792, by decide⟩,⟨55793, by decide⟩,⟨55794, by decide⟩,⟨55795, by decide⟩,⟨55796, by decide⟩,⟨55797, by decide⟩,⟨55798, by decide⟩,⟨55799, by decide⟩,⟨55800, by decide⟩,⟨55801, by decide⟩,⟨55802, by decide⟩]
def part6 : List (Fin 77381) := [⟨55803, by decide⟩,⟨55804, by decide⟩,⟨55805, by decide⟩,⟨55806, by decide⟩,⟨55807, by decide⟩,⟨55808, by decide⟩,⟨55809, by decide⟩,⟨55810, by decide⟩,⟨55811, by decide⟩,⟨55812, by decide⟩,⟨55813, by decide⟩,⟨55814, by decide⟩,⟨55815, by decide⟩,⟨55816, by decide⟩,⟨55817, by decide⟩,⟨55818, by decide⟩]
def part7 : List (Fin 77381) := [⟨55819, by decide⟩,⟨55820, by decide⟩,⟨55821, by decide⟩,⟨55822, by decide⟩,⟨55823, by decide⟩,⟨55824, by decide⟩,⟨55825, by decide⟩,⟨55826, by decide⟩,⟨55827, by decide⟩,⟨55828, by decide⟩,⟨55829, by decide⟩,⟨55830, by decide⟩,⟨55831, by decide⟩,⟨55832, by decide⟩,⟨55833, by decide⟩,⟨55834, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55707 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55707 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55707
