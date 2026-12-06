import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_55835`: IDs 55835 … 55962

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 55835 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_55835
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨55835, by decide⟩,⟨55836, by decide⟩,⟨55837, by decide⟩,⟨55838, by decide⟩,⟨55839, by decide⟩,⟨55840, by decide⟩,⟨55841, by decide⟩,⟨55842, by decide⟩,⟨55843, by decide⟩,⟨55844, by decide⟩,⟨55845, by decide⟩,⟨55846, by decide⟩,⟨55847, by decide⟩,⟨55848, by decide⟩,⟨55849, by decide⟩,⟨55850, by decide⟩]
def part1 : List (Fin 77381) := [⟨55851, by decide⟩,⟨55852, by decide⟩,⟨55853, by decide⟩,⟨55854, by decide⟩,⟨55855, by decide⟩,⟨55856, by decide⟩,⟨55857, by decide⟩,⟨55858, by decide⟩,⟨55859, by decide⟩,⟨55860, by decide⟩,⟨55861, by decide⟩,⟨55862, by decide⟩,⟨55863, by decide⟩,⟨55864, by decide⟩,⟨55865, by decide⟩,⟨55866, by decide⟩]
def part2 : List (Fin 77381) := [⟨55867, by decide⟩,⟨55868, by decide⟩,⟨55869, by decide⟩,⟨55870, by decide⟩,⟨55871, by decide⟩,⟨55872, by decide⟩,⟨55873, by decide⟩,⟨55874, by decide⟩,⟨55875, by decide⟩,⟨55876, by decide⟩,⟨55877, by decide⟩,⟨55878, by decide⟩,⟨55879, by decide⟩,⟨55880, by decide⟩,⟨55881, by decide⟩,⟨55882, by decide⟩]
def part3 : List (Fin 77381) := [⟨55883, by decide⟩,⟨55884, by decide⟩,⟨55885, by decide⟩,⟨55886, by decide⟩,⟨55887, by decide⟩,⟨55888, by decide⟩,⟨55889, by decide⟩,⟨55890, by decide⟩,⟨55891, by decide⟩,⟨55892, by decide⟩,⟨55893, by decide⟩,⟨55894, by decide⟩,⟨55895, by decide⟩,⟨55896, by decide⟩,⟨55897, by decide⟩,⟨55898, by decide⟩]
def part4 : List (Fin 77381) := [⟨55899, by decide⟩,⟨55900, by decide⟩,⟨55901, by decide⟩,⟨55902, by decide⟩,⟨55903, by decide⟩,⟨55904, by decide⟩,⟨55905, by decide⟩,⟨55906, by decide⟩,⟨55907, by decide⟩,⟨55908, by decide⟩,⟨55909, by decide⟩,⟨55910, by decide⟩,⟨55911, by decide⟩,⟨55912, by decide⟩,⟨55913, by decide⟩,⟨55914, by decide⟩]
def part5 : List (Fin 77381) := [⟨55915, by decide⟩,⟨55916, by decide⟩,⟨55917, by decide⟩,⟨55918, by decide⟩,⟨55919, by decide⟩,⟨55920, by decide⟩,⟨55921, by decide⟩,⟨55922, by decide⟩,⟨55923, by decide⟩,⟨55924, by decide⟩,⟨55925, by decide⟩,⟨55926, by decide⟩,⟨55927, by decide⟩,⟨55928, by decide⟩,⟨55929, by decide⟩,⟨55930, by decide⟩]
def part6 : List (Fin 77381) := [⟨55931, by decide⟩,⟨55932, by decide⟩,⟨55933, by decide⟩,⟨55934, by decide⟩,⟨55935, by decide⟩,⟨55936, by decide⟩,⟨55937, by decide⟩,⟨55938, by decide⟩,⟨55939, by decide⟩,⟨55940, by decide⟩,⟨55941, by decide⟩,⟨55942, by decide⟩,⟨55943, by decide⟩,⟨55944, by decide⟩,⟨55945, by decide⟩,⟨55946, by decide⟩]
def part7 : List (Fin 77381) := [⟨55947, by decide⟩,⟨55948, by decide⟩,⟨55949, by decide⟩,⟨55950, by decide⟩,⟨55951, by decide⟩,⟨55952, by decide⟩,⟨55953, by decide⟩,⟨55954, by decide⟩,⟨55955, by decide⟩,⟨55956, by decide⟩,⟨55957, by decide⟩,⟨55958, by decide⟩,⟨55959, by decide⟩,⟨55960, by decide⟩,⟨55961, by decide⟩,⟨55962, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 55835 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 55835 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_55835
