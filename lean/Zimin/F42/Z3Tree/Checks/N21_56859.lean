import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_56859`: IDs 56859 … 56986

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 56859 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_56859
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨56859, by decide⟩,⟨56860, by decide⟩,⟨56861, by decide⟩,⟨56862, by decide⟩,⟨56863, by decide⟩,⟨56864, by decide⟩,⟨56865, by decide⟩,⟨56866, by decide⟩,⟨56867, by decide⟩,⟨56868, by decide⟩,⟨56869, by decide⟩,⟨56870, by decide⟩,⟨56871, by decide⟩,⟨56872, by decide⟩,⟨56873, by decide⟩,⟨56874, by decide⟩]
def part1 : List (Fin 77381) := [⟨56875, by decide⟩,⟨56876, by decide⟩,⟨56877, by decide⟩,⟨56878, by decide⟩,⟨56879, by decide⟩,⟨56880, by decide⟩,⟨56881, by decide⟩,⟨56882, by decide⟩,⟨56883, by decide⟩,⟨56884, by decide⟩,⟨56885, by decide⟩,⟨56886, by decide⟩,⟨56887, by decide⟩,⟨56888, by decide⟩,⟨56889, by decide⟩,⟨56890, by decide⟩]
def part2 : List (Fin 77381) := [⟨56891, by decide⟩,⟨56892, by decide⟩,⟨56893, by decide⟩,⟨56894, by decide⟩,⟨56895, by decide⟩,⟨56896, by decide⟩,⟨56897, by decide⟩,⟨56898, by decide⟩,⟨56899, by decide⟩,⟨56900, by decide⟩,⟨56901, by decide⟩,⟨56902, by decide⟩,⟨56903, by decide⟩,⟨56904, by decide⟩,⟨56905, by decide⟩,⟨56906, by decide⟩]
def part3 : List (Fin 77381) := [⟨56907, by decide⟩,⟨56908, by decide⟩,⟨56909, by decide⟩,⟨56910, by decide⟩,⟨56911, by decide⟩,⟨56912, by decide⟩,⟨56913, by decide⟩,⟨56914, by decide⟩,⟨56915, by decide⟩,⟨56916, by decide⟩,⟨56917, by decide⟩,⟨56918, by decide⟩,⟨56919, by decide⟩,⟨56920, by decide⟩,⟨56921, by decide⟩,⟨56922, by decide⟩]
def part4 : List (Fin 77381) := [⟨56923, by decide⟩,⟨56924, by decide⟩,⟨56925, by decide⟩,⟨56926, by decide⟩,⟨56927, by decide⟩,⟨56928, by decide⟩,⟨56929, by decide⟩,⟨56930, by decide⟩,⟨56931, by decide⟩,⟨56932, by decide⟩,⟨56933, by decide⟩,⟨56934, by decide⟩,⟨56935, by decide⟩,⟨56936, by decide⟩,⟨56937, by decide⟩,⟨56938, by decide⟩]
def part5 : List (Fin 77381) := [⟨56939, by decide⟩,⟨56940, by decide⟩,⟨56941, by decide⟩,⟨56942, by decide⟩,⟨56943, by decide⟩,⟨56944, by decide⟩,⟨56945, by decide⟩,⟨56946, by decide⟩,⟨56947, by decide⟩,⟨56948, by decide⟩,⟨56949, by decide⟩,⟨56950, by decide⟩,⟨56951, by decide⟩,⟨56952, by decide⟩,⟨56953, by decide⟩,⟨56954, by decide⟩]
def part6 : List (Fin 77381) := [⟨56955, by decide⟩,⟨56956, by decide⟩,⟨56957, by decide⟩,⟨56958, by decide⟩,⟨56959, by decide⟩,⟨56960, by decide⟩,⟨56961, by decide⟩,⟨56962, by decide⟩,⟨56963, by decide⟩,⟨56964, by decide⟩,⟨56965, by decide⟩,⟨56966, by decide⟩,⟨56967, by decide⟩,⟨56968, by decide⟩,⟨56969, by decide⟩,⟨56970, by decide⟩]
def part7 : List (Fin 77381) := [⟨56971, by decide⟩,⟨56972, by decide⟩,⟨56973, by decide⟩,⟨56974, by decide⟩,⟨56975, by decide⟩,⟨56976, by decide⟩,⟨56977, by decide⟩,⟨56978, by decide⟩,⟨56979, by decide⟩,⟨56980, by decide⟩,⟨56981, by decide⟩,⟨56982, by decide⟩,⟨56983, by decide⟩,⟨56984, by decide⟩,⟨56985, by decide⟩,⟨56986, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 56859 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 56859 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_56859
