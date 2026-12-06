import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_59803`: IDs 59803 … 59930

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 59803 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_59803
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨59803, by decide⟩,⟨59804, by decide⟩,⟨59805, by decide⟩,⟨59806, by decide⟩,⟨59807, by decide⟩,⟨59808, by decide⟩,⟨59809, by decide⟩,⟨59810, by decide⟩,⟨59811, by decide⟩,⟨59812, by decide⟩,⟨59813, by decide⟩,⟨59814, by decide⟩,⟨59815, by decide⟩,⟨59816, by decide⟩,⟨59817, by decide⟩,⟨59818, by decide⟩]
def part1 : List (Fin 77381) := [⟨59819, by decide⟩,⟨59820, by decide⟩,⟨59821, by decide⟩,⟨59822, by decide⟩,⟨59823, by decide⟩,⟨59824, by decide⟩,⟨59825, by decide⟩,⟨59826, by decide⟩,⟨59827, by decide⟩,⟨59828, by decide⟩,⟨59829, by decide⟩,⟨59830, by decide⟩,⟨59831, by decide⟩,⟨59832, by decide⟩,⟨59833, by decide⟩,⟨59834, by decide⟩]
def part2 : List (Fin 77381) := [⟨59835, by decide⟩,⟨59836, by decide⟩,⟨59837, by decide⟩,⟨59838, by decide⟩,⟨59839, by decide⟩,⟨59840, by decide⟩,⟨59841, by decide⟩,⟨59842, by decide⟩,⟨59843, by decide⟩,⟨59844, by decide⟩,⟨59845, by decide⟩,⟨59846, by decide⟩,⟨59847, by decide⟩,⟨59848, by decide⟩,⟨59849, by decide⟩,⟨59850, by decide⟩]
def part3 : List (Fin 77381) := [⟨59851, by decide⟩,⟨59852, by decide⟩,⟨59853, by decide⟩,⟨59854, by decide⟩,⟨59855, by decide⟩,⟨59856, by decide⟩,⟨59857, by decide⟩,⟨59858, by decide⟩,⟨59859, by decide⟩,⟨59860, by decide⟩,⟨59861, by decide⟩,⟨59862, by decide⟩,⟨59863, by decide⟩,⟨59864, by decide⟩,⟨59865, by decide⟩,⟨59866, by decide⟩]
def part4 : List (Fin 77381) := [⟨59867, by decide⟩,⟨59868, by decide⟩,⟨59869, by decide⟩,⟨59870, by decide⟩,⟨59871, by decide⟩,⟨59872, by decide⟩,⟨59873, by decide⟩,⟨59874, by decide⟩,⟨59875, by decide⟩,⟨59876, by decide⟩,⟨59877, by decide⟩,⟨59878, by decide⟩,⟨59879, by decide⟩,⟨59880, by decide⟩,⟨59881, by decide⟩,⟨59882, by decide⟩]
def part5 : List (Fin 77381) := [⟨59883, by decide⟩,⟨59884, by decide⟩,⟨59885, by decide⟩,⟨59886, by decide⟩,⟨59887, by decide⟩,⟨59888, by decide⟩,⟨59889, by decide⟩,⟨59890, by decide⟩,⟨59891, by decide⟩,⟨59892, by decide⟩,⟨59893, by decide⟩,⟨59894, by decide⟩,⟨59895, by decide⟩,⟨59896, by decide⟩,⟨59897, by decide⟩,⟨59898, by decide⟩]
def part6 : List (Fin 77381) := [⟨59899, by decide⟩,⟨59900, by decide⟩,⟨59901, by decide⟩,⟨59902, by decide⟩,⟨59903, by decide⟩,⟨59904, by decide⟩,⟨59905, by decide⟩,⟨59906, by decide⟩,⟨59907, by decide⟩,⟨59908, by decide⟩,⟨59909, by decide⟩,⟨59910, by decide⟩,⟨59911, by decide⟩,⟨59912, by decide⟩,⟨59913, by decide⟩,⟨59914, by decide⟩]
def part7 : List (Fin 77381) := [⟨59915, by decide⟩,⟨59916, by decide⟩,⟨59917, by decide⟩,⟨59918, by decide⟩,⟨59919, by decide⟩,⟨59920, by decide⟩,⟨59921, by decide⟩,⟨59922, by decide⟩,⟨59923, by decide⟩,⟨59924, by decide⟩,⟨59925, by decide⟩,⟨59926, by decide⟩,⟨59927, by decide⟩,⟨59928, by decide⟩,⟨59929, by decide⟩,⟨59930, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 59803 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 59803 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_59803
