import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_39843`: IDs 39843 … 39970

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 39843 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_39843
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨39843, by decide⟩,⟨39844, by decide⟩,⟨39845, by decide⟩,⟨39846, by decide⟩,⟨39847, by decide⟩,⟨39848, by decide⟩,⟨39849, by decide⟩,⟨39850, by decide⟩,⟨39851, by decide⟩,⟨39852, by decide⟩,⟨39853, by decide⟩,⟨39854, by decide⟩,⟨39855, by decide⟩,⟨39856, by decide⟩,⟨39857, by decide⟩,⟨39858, by decide⟩]
def part1 : List (Fin 77381) := [⟨39859, by decide⟩,⟨39860, by decide⟩,⟨39861, by decide⟩,⟨39862, by decide⟩,⟨39863, by decide⟩,⟨39864, by decide⟩,⟨39865, by decide⟩,⟨39866, by decide⟩,⟨39867, by decide⟩,⟨39868, by decide⟩,⟨39869, by decide⟩,⟨39870, by decide⟩,⟨39871, by decide⟩,⟨39872, by decide⟩,⟨39873, by decide⟩,⟨39874, by decide⟩]
def part2 : List (Fin 77381) := [⟨39875, by decide⟩,⟨39876, by decide⟩,⟨39877, by decide⟩,⟨39878, by decide⟩,⟨39879, by decide⟩,⟨39880, by decide⟩,⟨39881, by decide⟩,⟨39882, by decide⟩,⟨39883, by decide⟩,⟨39884, by decide⟩,⟨39885, by decide⟩,⟨39886, by decide⟩,⟨39887, by decide⟩,⟨39888, by decide⟩,⟨39889, by decide⟩,⟨39890, by decide⟩]
def part3 : List (Fin 77381) := [⟨39891, by decide⟩,⟨39892, by decide⟩,⟨39893, by decide⟩,⟨39894, by decide⟩,⟨39895, by decide⟩,⟨39896, by decide⟩,⟨39897, by decide⟩,⟨39898, by decide⟩,⟨39899, by decide⟩,⟨39900, by decide⟩,⟨39901, by decide⟩,⟨39902, by decide⟩,⟨39903, by decide⟩,⟨39904, by decide⟩,⟨39905, by decide⟩,⟨39906, by decide⟩]
def part4 : List (Fin 77381) := [⟨39907, by decide⟩,⟨39908, by decide⟩,⟨39909, by decide⟩,⟨39910, by decide⟩,⟨39911, by decide⟩,⟨39912, by decide⟩,⟨39913, by decide⟩,⟨39914, by decide⟩,⟨39915, by decide⟩,⟨39916, by decide⟩,⟨39917, by decide⟩,⟨39918, by decide⟩,⟨39919, by decide⟩,⟨39920, by decide⟩,⟨39921, by decide⟩,⟨39922, by decide⟩]
def part5 : List (Fin 77381) := [⟨39923, by decide⟩,⟨39924, by decide⟩,⟨39925, by decide⟩,⟨39926, by decide⟩,⟨39927, by decide⟩,⟨39928, by decide⟩,⟨39929, by decide⟩,⟨39930, by decide⟩,⟨39931, by decide⟩,⟨39932, by decide⟩,⟨39933, by decide⟩,⟨39934, by decide⟩,⟨39935, by decide⟩,⟨39936, by decide⟩,⟨39937, by decide⟩,⟨39938, by decide⟩]
def part6 : List (Fin 77381) := [⟨39939, by decide⟩,⟨39940, by decide⟩,⟨39941, by decide⟩,⟨39942, by decide⟩,⟨39943, by decide⟩,⟨39944, by decide⟩,⟨39945, by decide⟩,⟨39946, by decide⟩,⟨39947, by decide⟩,⟨39948, by decide⟩,⟨39949, by decide⟩,⟨39950, by decide⟩,⟨39951, by decide⟩,⟨39952, by decide⟩,⟨39953, by decide⟩,⟨39954, by decide⟩]
def part7 : List (Fin 77381) := [⟨39955, by decide⟩,⟨39956, by decide⟩,⟨39957, by decide⟩,⟨39958, by decide⟩,⟨39959, by decide⟩,⟨39960, by decide⟩,⟨39961, by decide⟩,⟨39962, by decide⟩,⟨39963, by decide⟩,⟨39964, by decide⟩,⟨39965, by decide⟩,⟨39966, by decide⟩,⟨39967, by decide⟩,⟨39968, by decide⟩,⟨39969, by decide⟩,⟨39970, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 39843 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 39843 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_39843
