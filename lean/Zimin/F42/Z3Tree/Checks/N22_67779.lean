import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67779`: IDs 67779 … 67906

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67779 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67779
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67779, by decide⟩,⟨67780, by decide⟩,⟨67781, by decide⟩,⟨67782, by decide⟩,⟨67783, by decide⟩,⟨67784, by decide⟩,⟨67785, by decide⟩,⟨67786, by decide⟩,⟨67787, by decide⟩,⟨67788, by decide⟩,⟨67789, by decide⟩,⟨67790, by decide⟩,⟨67791, by decide⟩,⟨67792, by decide⟩,⟨67793, by decide⟩,⟨67794, by decide⟩]
def part1 : List (Fin 77381) := [⟨67795, by decide⟩,⟨67796, by decide⟩,⟨67797, by decide⟩,⟨67798, by decide⟩,⟨67799, by decide⟩,⟨67800, by decide⟩,⟨67801, by decide⟩,⟨67802, by decide⟩,⟨67803, by decide⟩,⟨67804, by decide⟩,⟨67805, by decide⟩,⟨67806, by decide⟩,⟨67807, by decide⟩,⟨67808, by decide⟩,⟨67809, by decide⟩,⟨67810, by decide⟩]
def part2 : List (Fin 77381) := [⟨67811, by decide⟩,⟨67812, by decide⟩,⟨67813, by decide⟩,⟨67814, by decide⟩,⟨67815, by decide⟩,⟨67816, by decide⟩,⟨67817, by decide⟩,⟨67818, by decide⟩,⟨67819, by decide⟩,⟨67820, by decide⟩,⟨67821, by decide⟩,⟨67822, by decide⟩,⟨67823, by decide⟩,⟨67824, by decide⟩,⟨67825, by decide⟩,⟨67826, by decide⟩]
def part3 : List (Fin 77381) := [⟨67827, by decide⟩,⟨67828, by decide⟩,⟨67829, by decide⟩,⟨67830, by decide⟩,⟨67831, by decide⟩,⟨67832, by decide⟩,⟨67833, by decide⟩,⟨67834, by decide⟩,⟨67835, by decide⟩,⟨67836, by decide⟩,⟨67837, by decide⟩,⟨67838, by decide⟩,⟨67839, by decide⟩,⟨67840, by decide⟩,⟨67841, by decide⟩,⟨67842, by decide⟩]
def part4 : List (Fin 77381) := [⟨67843, by decide⟩,⟨67844, by decide⟩,⟨67845, by decide⟩,⟨67846, by decide⟩,⟨67847, by decide⟩,⟨67848, by decide⟩,⟨67849, by decide⟩,⟨67850, by decide⟩,⟨67851, by decide⟩,⟨67852, by decide⟩,⟨67853, by decide⟩,⟨67854, by decide⟩,⟨67855, by decide⟩,⟨67856, by decide⟩,⟨67857, by decide⟩,⟨67858, by decide⟩]
def part5 : List (Fin 77381) := [⟨67859, by decide⟩,⟨67860, by decide⟩,⟨67861, by decide⟩,⟨67862, by decide⟩,⟨67863, by decide⟩,⟨67864, by decide⟩,⟨67865, by decide⟩,⟨67866, by decide⟩,⟨67867, by decide⟩,⟨67868, by decide⟩,⟨67869, by decide⟩,⟨67870, by decide⟩,⟨67871, by decide⟩,⟨67872, by decide⟩,⟨67873, by decide⟩,⟨67874, by decide⟩]
def part6 : List (Fin 77381) := [⟨67875, by decide⟩,⟨67876, by decide⟩,⟨67877, by decide⟩,⟨67878, by decide⟩,⟨67879, by decide⟩,⟨67880, by decide⟩,⟨67881, by decide⟩,⟨67882, by decide⟩,⟨67883, by decide⟩,⟨67884, by decide⟩,⟨67885, by decide⟩,⟨67886, by decide⟩,⟨67887, by decide⟩,⟨67888, by decide⟩,⟨67889, by decide⟩,⟨67890, by decide⟩]
def part7 : List (Fin 77381) := [⟨67891, by decide⟩,⟨67892, by decide⟩,⟨67893, by decide⟩,⟨67894, by decide⟩,⟨67895, by decide⟩,⟨67896, by decide⟩,⟨67897, by decide⟩,⟨67898, by decide⟩,⟨67899, by decide⟩,⟨67900, by decide⟩,⟨67901, by decide⟩,⟨67902, by decide⟩,⟨67903, by decide⟩,⟨67904, by decide⟩,⟨67905, by decide⟩,⟨67906, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67779 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67779 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67779
