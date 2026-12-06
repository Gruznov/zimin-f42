import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_61851`: IDs 61851 … 61978

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 61851 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_61851
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨61851, by decide⟩,⟨61852, by decide⟩,⟨61853, by decide⟩,⟨61854, by decide⟩,⟨61855, by decide⟩,⟨61856, by decide⟩,⟨61857, by decide⟩,⟨61858, by decide⟩,⟨61859, by decide⟩,⟨61860, by decide⟩,⟨61861, by decide⟩,⟨61862, by decide⟩,⟨61863, by decide⟩,⟨61864, by decide⟩,⟨61865, by decide⟩,⟨61866, by decide⟩]
def part1 : List (Fin 77381) := [⟨61867, by decide⟩,⟨61868, by decide⟩,⟨61869, by decide⟩,⟨61870, by decide⟩,⟨61871, by decide⟩,⟨61872, by decide⟩,⟨61873, by decide⟩,⟨61874, by decide⟩,⟨61875, by decide⟩,⟨61876, by decide⟩,⟨61877, by decide⟩,⟨61878, by decide⟩,⟨61879, by decide⟩,⟨61880, by decide⟩,⟨61881, by decide⟩,⟨61882, by decide⟩]
def part2 : List (Fin 77381) := [⟨61883, by decide⟩,⟨61884, by decide⟩,⟨61885, by decide⟩,⟨61886, by decide⟩,⟨61887, by decide⟩,⟨61888, by decide⟩,⟨61889, by decide⟩,⟨61890, by decide⟩,⟨61891, by decide⟩,⟨61892, by decide⟩,⟨61893, by decide⟩,⟨61894, by decide⟩,⟨61895, by decide⟩,⟨61896, by decide⟩,⟨61897, by decide⟩,⟨61898, by decide⟩]
def part3 : List (Fin 77381) := [⟨61899, by decide⟩,⟨61900, by decide⟩,⟨61901, by decide⟩,⟨61902, by decide⟩,⟨61903, by decide⟩,⟨61904, by decide⟩,⟨61905, by decide⟩,⟨61906, by decide⟩,⟨61907, by decide⟩,⟨61908, by decide⟩,⟨61909, by decide⟩,⟨61910, by decide⟩,⟨61911, by decide⟩,⟨61912, by decide⟩,⟨61913, by decide⟩,⟨61914, by decide⟩]
def part4 : List (Fin 77381) := [⟨61915, by decide⟩,⟨61916, by decide⟩,⟨61917, by decide⟩,⟨61918, by decide⟩,⟨61919, by decide⟩,⟨61920, by decide⟩,⟨61921, by decide⟩,⟨61922, by decide⟩,⟨61923, by decide⟩,⟨61924, by decide⟩,⟨61925, by decide⟩,⟨61926, by decide⟩,⟨61927, by decide⟩,⟨61928, by decide⟩,⟨61929, by decide⟩,⟨61930, by decide⟩]
def part5 : List (Fin 77381) := [⟨61931, by decide⟩,⟨61932, by decide⟩,⟨61933, by decide⟩,⟨61934, by decide⟩,⟨61935, by decide⟩,⟨61936, by decide⟩,⟨61937, by decide⟩,⟨61938, by decide⟩,⟨61939, by decide⟩,⟨61940, by decide⟩,⟨61941, by decide⟩,⟨61942, by decide⟩,⟨61943, by decide⟩,⟨61944, by decide⟩,⟨61945, by decide⟩,⟨61946, by decide⟩]
def part6 : List (Fin 77381) := [⟨61947, by decide⟩,⟨61948, by decide⟩,⟨61949, by decide⟩,⟨61950, by decide⟩,⟨61951, by decide⟩,⟨61952, by decide⟩,⟨61953, by decide⟩,⟨61954, by decide⟩,⟨61955, by decide⟩,⟨61956, by decide⟩,⟨61957, by decide⟩,⟨61958, by decide⟩,⟨61959, by decide⟩,⟨61960, by decide⟩,⟨61961, by decide⟩,⟨61962, by decide⟩]
def part7 : List (Fin 77381) := [⟨61963, by decide⟩,⟨61964, by decide⟩,⟨61965, by decide⟩,⟨61966, by decide⟩,⟨61967, by decide⟩,⟨61968, by decide⟩,⟨61969, by decide⟩,⟨61970, by decide⟩,⟨61971, by decide⟩,⟨61972, by decide⟩,⟨61973, by decide⟩,⟨61974, by decide⟩,⟨61975, by decide⟩,⟨61976, by decide⟩,⟨61977, by decide⟩,⟨61978, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 61851 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 61851 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_61851
