import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N19_44835`: IDs 44835 … 44962

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 44835 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N19_44835
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨44835, by decide⟩,⟨44836, by decide⟩,⟨44837, by decide⟩,⟨44838, by decide⟩,⟨44839, by decide⟩,⟨44840, by decide⟩,⟨44841, by decide⟩,⟨44842, by decide⟩,⟨44843, by decide⟩,⟨44844, by decide⟩,⟨44845, by decide⟩,⟨44846, by decide⟩,⟨44847, by decide⟩,⟨44848, by decide⟩,⟨44849, by decide⟩,⟨44850, by decide⟩]
def part1 : List (Fin 77381) := [⟨44851, by decide⟩,⟨44852, by decide⟩,⟨44853, by decide⟩,⟨44854, by decide⟩,⟨44855, by decide⟩,⟨44856, by decide⟩,⟨44857, by decide⟩,⟨44858, by decide⟩,⟨44859, by decide⟩,⟨44860, by decide⟩,⟨44861, by decide⟩,⟨44862, by decide⟩,⟨44863, by decide⟩,⟨44864, by decide⟩,⟨44865, by decide⟩,⟨44866, by decide⟩]
def part2 : List (Fin 77381) := [⟨44867, by decide⟩,⟨44868, by decide⟩,⟨44869, by decide⟩,⟨44870, by decide⟩,⟨44871, by decide⟩,⟨44872, by decide⟩,⟨44873, by decide⟩,⟨44874, by decide⟩,⟨44875, by decide⟩,⟨44876, by decide⟩,⟨44877, by decide⟩,⟨44878, by decide⟩,⟨44879, by decide⟩,⟨44880, by decide⟩,⟨44881, by decide⟩,⟨44882, by decide⟩]
def part3 : List (Fin 77381) := [⟨44883, by decide⟩,⟨44884, by decide⟩,⟨44885, by decide⟩,⟨44886, by decide⟩,⟨44887, by decide⟩,⟨44888, by decide⟩,⟨44889, by decide⟩,⟨44890, by decide⟩,⟨44891, by decide⟩,⟨44892, by decide⟩,⟨44893, by decide⟩,⟨44894, by decide⟩,⟨44895, by decide⟩,⟨44896, by decide⟩,⟨44897, by decide⟩,⟨44898, by decide⟩]
def part4 : List (Fin 77381) := [⟨44899, by decide⟩,⟨44900, by decide⟩,⟨44901, by decide⟩,⟨44902, by decide⟩,⟨44903, by decide⟩,⟨44904, by decide⟩,⟨44905, by decide⟩,⟨44906, by decide⟩,⟨44907, by decide⟩,⟨44908, by decide⟩,⟨44909, by decide⟩,⟨44910, by decide⟩,⟨44911, by decide⟩,⟨44912, by decide⟩,⟨44913, by decide⟩,⟨44914, by decide⟩]
def part5 : List (Fin 77381) := [⟨44915, by decide⟩,⟨44916, by decide⟩,⟨44917, by decide⟩,⟨44918, by decide⟩,⟨44919, by decide⟩,⟨44920, by decide⟩,⟨44921, by decide⟩,⟨44922, by decide⟩,⟨44923, by decide⟩,⟨44924, by decide⟩,⟨44925, by decide⟩,⟨44926, by decide⟩,⟨44927, by decide⟩,⟨44928, by decide⟩,⟨44929, by decide⟩,⟨44930, by decide⟩]
def part6 : List (Fin 77381) := [⟨44931, by decide⟩,⟨44932, by decide⟩,⟨44933, by decide⟩,⟨44934, by decide⟩,⟨44935, by decide⟩,⟨44936, by decide⟩,⟨44937, by decide⟩,⟨44938, by decide⟩,⟨44939, by decide⟩,⟨44940, by decide⟩,⟨44941, by decide⟩,⟨44942, by decide⟩,⟨44943, by decide⟩,⟨44944, by decide⟩,⟨44945, by decide⟩,⟨44946, by decide⟩]
def part7 : List (Fin 77381) := [⟨44947, by decide⟩,⟨44948, by decide⟩,⟨44949, by decide⟩,⟨44950, by decide⟩,⟨44951, by decide⟩,⟨44952, by decide⟩,⟨44953, by decide⟩,⟨44954, by decide⟩,⟨44955, by decide⟩,⟨44956, by decide⟩,⟨44957, by decide⟩,⟨44958, by decide⟩,⟨44959, by decide⟩,⟨44960, by decide⟩,⟨44961, by decide⟩,⟨44962, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 44835 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 44835 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N19_44835
