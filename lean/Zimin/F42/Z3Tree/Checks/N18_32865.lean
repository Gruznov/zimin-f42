import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_32865`: IDs 32865 … 32992

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 32865 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_32865
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨32865, by decide⟩,⟨32866, by decide⟩,⟨32867, by decide⟩,⟨32868, by decide⟩,⟨32869, by decide⟩,⟨32870, by decide⟩,⟨32871, by decide⟩,⟨32872, by decide⟩,⟨32873, by decide⟩,⟨32874, by decide⟩,⟨32875, by decide⟩,⟨32876, by decide⟩,⟨32877, by decide⟩,⟨32878, by decide⟩,⟨32879, by decide⟩,⟨32880, by decide⟩]
def part1 : List (Fin 77381) := [⟨32881, by decide⟩,⟨32882, by decide⟩,⟨32883, by decide⟩,⟨32884, by decide⟩,⟨32885, by decide⟩,⟨32886, by decide⟩,⟨32887, by decide⟩,⟨32888, by decide⟩,⟨32889, by decide⟩,⟨32890, by decide⟩,⟨32891, by decide⟩,⟨32892, by decide⟩,⟨32893, by decide⟩,⟨32894, by decide⟩,⟨32895, by decide⟩,⟨32896, by decide⟩]
def part2 : List (Fin 77381) := [⟨32897, by decide⟩,⟨32898, by decide⟩,⟨32899, by decide⟩,⟨32900, by decide⟩,⟨32901, by decide⟩,⟨32902, by decide⟩,⟨32903, by decide⟩,⟨32904, by decide⟩,⟨32905, by decide⟩,⟨32906, by decide⟩,⟨32907, by decide⟩,⟨32908, by decide⟩,⟨32909, by decide⟩,⟨32910, by decide⟩,⟨32911, by decide⟩,⟨32912, by decide⟩]
def part3 : List (Fin 77381) := [⟨32913, by decide⟩,⟨32914, by decide⟩,⟨32915, by decide⟩,⟨32916, by decide⟩,⟨32917, by decide⟩,⟨32918, by decide⟩,⟨32919, by decide⟩,⟨32920, by decide⟩,⟨32921, by decide⟩,⟨32922, by decide⟩,⟨32923, by decide⟩,⟨32924, by decide⟩,⟨32925, by decide⟩,⟨32926, by decide⟩,⟨32927, by decide⟩,⟨32928, by decide⟩]
def part4 : List (Fin 77381) := [⟨32929, by decide⟩,⟨32930, by decide⟩,⟨32931, by decide⟩,⟨32932, by decide⟩,⟨32933, by decide⟩,⟨32934, by decide⟩,⟨32935, by decide⟩,⟨32936, by decide⟩,⟨32937, by decide⟩,⟨32938, by decide⟩,⟨32939, by decide⟩,⟨32940, by decide⟩,⟨32941, by decide⟩,⟨32942, by decide⟩,⟨32943, by decide⟩,⟨32944, by decide⟩]
def part5 : List (Fin 77381) := [⟨32945, by decide⟩,⟨32946, by decide⟩,⟨32947, by decide⟩,⟨32948, by decide⟩,⟨32949, by decide⟩,⟨32950, by decide⟩,⟨32951, by decide⟩,⟨32952, by decide⟩,⟨32953, by decide⟩,⟨32954, by decide⟩,⟨32955, by decide⟩,⟨32956, by decide⟩,⟨32957, by decide⟩,⟨32958, by decide⟩,⟨32959, by decide⟩,⟨32960, by decide⟩]
def part6 : List (Fin 77381) := [⟨32961, by decide⟩,⟨32962, by decide⟩,⟨32963, by decide⟩,⟨32964, by decide⟩,⟨32965, by decide⟩,⟨32966, by decide⟩,⟨32967, by decide⟩,⟨32968, by decide⟩,⟨32969, by decide⟩,⟨32970, by decide⟩,⟨32971, by decide⟩,⟨32972, by decide⟩,⟨32973, by decide⟩,⟨32974, by decide⟩,⟨32975, by decide⟩,⟨32976, by decide⟩]
def part7 : List (Fin 77381) := [⟨32977, by decide⟩,⟨32978, by decide⟩,⟨32979, by decide⟩,⟨32980, by decide⟩,⟨32981, by decide⟩,⟨32982, by decide⟩,⟨32983, by decide⟩,⟨32984, by decide⟩,⟨32985, by decide⟩,⟨32986, by decide⟩,⟨32987, by decide⟩,⟨32988, by decide⟩,⟨32989, by decide⟩,⟨32990, by decide⟩,⟨32991, by decide⟩,⟨32992, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 32865 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 32865 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_32865
