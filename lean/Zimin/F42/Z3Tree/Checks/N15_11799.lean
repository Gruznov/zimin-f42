import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11799`: IDs 11799 … 11926

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11799 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11799
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11799, by decide⟩,⟨11800, by decide⟩,⟨11801, by decide⟩,⟨11802, by decide⟩,⟨11803, by decide⟩,⟨11804, by decide⟩,⟨11805, by decide⟩,⟨11806, by decide⟩,⟨11807, by decide⟩,⟨11808, by decide⟩,⟨11809, by decide⟩,⟨11810, by decide⟩,⟨11811, by decide⟩,⟨11812, by decide⟩,⟨11813, by decide⟩,⟨11814, by decide⟩]
def part1 : List (Fin 77381) := [⟨11815, by decide⟩,⟨11816, by decide⟩,⟨11817, by decide⟩,⟨11818, by decide⟩,⟨11819, by decide⟩,⟨11820, by decide⟩,⟨11821, by decide⟩,⟨11822, by decide⟩,⟨11823, by decide⟩,⟨11824, by decide⟩,⟨11825, by decide⟩,⟨11826, by decide⟩,⟨11827, by decide⟩,⟨11828, by decide⟩,⟨11829, by decide⟩,⟨11830, by decide⟩]
def part2 : List (Fin 77381) := [⟨11831, by decide⟩,⟨11832, by decide⟩,⟨11833, by decide⟩,⟨11834, by decide⟩,⟨11835, by decide⟩,⟨11836, by decide⟩,⟨11837, by decide⟩,⟨11838, by decide⟩,⟨11839, by decide⟩,⟨11840, by decide⟩,⟨11841, by decide⟩,⟨11842, by decide⟩,⟨11843, by decide⟩,⟨11844, by decide⟩,⟨11845, by decide⟩,⟨11846, by decide⟩]
def part3 : List (Fin 77381) := [⟨11847, by decide⟩,⟨11848, by decide⟩,⟨11849, by decide⟩,⟨11850, by decide⟩,⟨11851, by decide⟩,⟨11852, by decide⟩,⟨11853, by decide⟩,⟨11854, by decide⟩,⟨11855, by decide⟩,⟨11856, by decide⟩,⟨11857, by decide⟩,⟨11858, by decide⟩,⟨11859, by decide⟩,⟨11860, by decide⟩,⟨11861, by decide⟩,⟨11862, by decide⟩]
def part4 : List (Fin 77381) := [⟨11863, by decide⟩,⟨11864, by decide⟩,⟨11865, by decide⟩,⟨11866, by decide⟩,⟨11867, by decide⟩,⟨11868, by decide⟩,⟨11869, by decide⟩,⟨11870, by decide⟩,⟨11871, by decide⟩,⟨11872, by decide⟩,⟨11873, by decide⟩,⟨11874, by decide⟩,⟨11875, by decide⟩,⟨11876, by decide⟩,⟨11877, by decide⟩,⟨11878, by decide⟩]
def part5 : List (Fin 77381) := [⟨11879, by decide⟩,⟨11880, by decide⟩,⟨11881, by decide⟩,⟨11882, by decide⟩,⟨11883, by decide⟩,⟨11884, by decide⟩,⟨11885, by decide⟩,⟨11886, by decide⟩,⟨11887, by decide⟩,⟨11888, by decide⟩,⟨11889, by decide⟩,⟨11890, by decide⟩,⟨11891, by decide⟩,⟨11892, by decide⟩,⟨11893, by decide⟩,⟨11894, by decide⟩]
def part6 : List (Fin 77381) := [⟨11895, by decide⟩,⟨11896, by decide⟩,⟨11897, by decide⟩,⟨11898, by decide⟩,⟨11899, by decide⟩,⟨11900, by decide⟩,⟨11901, by decide⟩,⟨11902, by decide⟩,⟨11903, by decide⟩,⟨11904, by decide⟩,⟨11905, by decide⟩,⟨11906, by decide⟩,⟨11907, by decide⟩,⟨11908, by decide⟩,⟨11909, by decide⟩,⟨11910, by decide⟩]
def part7 : List (Fin 77381) := [⟨11911, by decide⟩,⟨11912, by decide⟩,⟨11913, by decide⟩,⟨11914, by decide⟩,⟨11915, by decide⟩,⟨11916, by decide⟩,⟨11917, by decide⟩,⟨11918, by decide⟩,⟨11919, by decide⟩,⟨11920, by decide⟩,⟨11921, by decide⟩,⟨11922, by decide⟩,⟨11923, by decide⟩,⟨11924, by decide⟩,⟨11925, by decide⟩,⟨11926, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11799 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11799 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11799
