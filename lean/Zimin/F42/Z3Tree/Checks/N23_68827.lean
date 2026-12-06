import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_68827`: IDs 68827 … 68954

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 68827 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_68827
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨68827, by decide⟩,⟨68828, by decide⟩,⟨68829, by decide⟩,⟨68830, by decide⟩,⟨68831, by decide⟩,⟨68832, by decide⟩,⟨68833, by decide⟩,⟨68834, by decide⟩,⟨68835, by decide⟩,⟨68836, by decide⟩,⟨68837, by decide⟩,⟨68838, by decide⟩,⟨68839, by decide⟩,⟨68840, by decide⟩,⟨68841, by decide⟩,⟨68842, by decide⟩]
def part1 : List (Fin 77381) := [⟨68843, by decide⟩,⟨68844, by decide⟩,⟨68845, by decide⟩,⟨68846, by decide⟩,⟨68847, by decide⟩,⟨68848, by decide⟩,⟨68849, by decide⟩,⟨68850, by decide⟩,⟨68851, by decide⟩,⟨68852, by decide⟩,⟨68853, by decide⟩,⟨68854, by decide⟩,⟨68855, by decide⟩,⟨68856, by decide⟩,⟨68857, by decide⟩,⟨68858, by decide⟩]
def part2 : List (Fin 77381) := [⟨68859, by decide⟩,⟨68860, by decide⟩,⟨68861, by decide⟩,⟨68862, by decide⟩,⟨68863, by decide⟩,⟨68864, by decide⟩,⟨68865, by decide⟩,⟨68866, by decide⟩,⟨68867, by decide⟩,⟨68868, by decide⟩,⟨68869, by decide⟩,⟨68870, by decide⟩,⟨68871, by decide⟩,⟨68872, by decide⟩,⟨68873, by decide⟩,⟨68874, by decide⟩]
def part3 : List (Fin 77381) := [⟨68875, by decide⟩,⟨68876, by decide⟩,⟨68877, by decide⟩,⟨68878, by decide⟩,⟨68879, by decide⟩,⟨68880, by decide⟩,⟨68881, by decide⟩,⟨68882, by decide⟩,⟨68883, by decide⟩,⟨68884, by decide⟩,⟨68885, by decide⟩,⟨68886, by decide⟩,⟨68887, by decide⟩,⟨68888, by decide⟩,⟨68889, by decide⟩,⟨68890, by decide⟩]
def part4 : List (Fin 77381) := [⟨68891, by decide⟩,⟨68892, by decide⟩,⟨68893, by decide⟩,⟨68894, by decide⟩,⟨68895, by decide⟩,⟨68896, by decide⟩,⟨68897, by decide⟩,⟨68898, by decide⟩,⟨68899, by decide⟩,⟨68900, by decide⟩,⟨68901, by decide⟩,⟨68902, by decide⟩,⟨68903, by decide⟩,⟨68904, by decide⟩,⟨68905, by decide⟩,⟨68906, by decide⟩]
def part5 : List (Fin 77381) := [⟨68907, by decide⟩,⟨68908, by decide⟩,⟨68909, by decide⟩,⟨68910, by decide⟩,⟨68911, by decide⟩,⟨68912, by decide⟩,⟨68913, by decide⟩,⟨68914, by decide⟩,⟨68915, by decide⟩,⟨68916, by decide⟩,⟨68917, by decide⟩,⟨68918, by decide⟩,⟨68919, by decide⟩,⟨68920, by decide⟩,⟨68921, by decide⟩,⟨68922, by decide⟩]
def part6 : List (Fin 77381) := [⟨68923, by decide⟩,⟨68924, by decide⟩,⟨68925, by decide⟩,⟨68926, by decide⟩,⟨68927, by decide⟩,⟨68928, by decide⟩,⟨68929, by decide⟩,⟨68930, by decide⟩,⟨68931, by decide⟩,⟨68932, by decide⟩,⟨68933, by decide⟩,⟨68934, by decide⟩,⟨68935, by decide⟩,⟨68936, by decide⟩,⟨68937, by decide⟩,⟨68938, by decide⟩]
def part7 : List (Fin 77381) := [⟨68939, by decide⟩,⟨68940, by decide⟩,⟨68941, by decide⟩,⟨68942, by decide⟩,⟨68943, by decide⟩,⟨68944, by decide⟩,⟨68945, by decide⟩,⟨68946, by decide⟩,⟨68947, by decide⟩,⟨68948, by decide⟩,⟨68949, by decide⟩,⟨68950, by decide⟩,⟨68951, by decide⟩,⟨68952, by decide⟩,⟨68953, by decide⟩,⟨68954, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 68827 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 68827 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_68827
