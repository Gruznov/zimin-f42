import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_19083`: IDs 19083 … 19210

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 19083 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_19083
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨19083, by decide⟩,⟨19084, by decide⟩,⟨19085, by decide⟩,⟨19086, by decide⟩,⟨19087, by decide⟩,⟨19088, by decide⟩,⟨19089, by decide⟩,⟨19090, by decide⟩,⟨19091, by decide⟩,⟨19092, by decide⟩,⟨19093, by decide⟩,⟨19094, by decide⟩,⟨19095, by decide⟩,⟨19096, by decide⟩,⟨19097, by decide⟩,⟨19098, by decide⟩]
def part1 : List (Fin 77381) := [⟨19099, by decide⟩,⟨19100, by decide⟩,⟨19101, by decide⟩,⟨19102, by decide⟩,⟨19103, by decide⟩,⟨19104, by decide⟩,⟨19105, by decide⟩,⟨19106, by decide⟩,⟨19107, by decide⟩,⟨19108, by decide⟩,⟨19109, by decide⟩,⟨19110, by decide⟩,⟨19111, by decide⟩,⟨19112, by decide⟩,⟨19113, by decide⟩,⟨19114, by decide⟩]
def part2 : List (Fin 77381) := [⟨19115, by decide⟩,⟨19116, by decide⟩,⟨19117, by decide⟩,⟨19118, by decide⟩,⟨19119, by decide⟩,⟨19120, by decide⟩,⟨19121, by decide⟩,⟨19122, by decide⟩,⟨19123, by decide⟩,⟨19124, by decide⟩,⟨19125, by decide⟩,⟨19126, by decide⟩,⟨19127, by decide⟩,⟨19128, by decide⟩,⟨19129, by decide⟩,⟨19130, by decide⟩]
def part3 : List (Fin 77381) := [⟨19131, by decide⟩,⟨19132, by decide⟩,⟨19133, by decide⟩,⟨19134, by decide⟩,⟨19135, by decide⟩,⟨19136, by decide⟩,⟨19137, by decide⟩,⟨19138, by decide⟩,⟨19139, by decide⟩,⟨19140, by decide⟩,⟨19141, by decide⟩,⟨19142, by decide⟩,⟨19143, by decide⟩,⟨19144, by decide⟩,⟨19145, by decide⟩,⟨19146, by decide⟩]
def part4 : List (Fin 77381) := [⟨19147, by decide⟩,⟨19148, by decide⟩,⟨19149, by decide⟩,⟨19150, by decide⟩,⟨19151, by decide⟩,⟨19152, by decide⟩,⟨19153, by decide⟩,⟨19154, by decide⟩,⟨19155, by decide⟩,⟨19156, by decide⟩,⟨19157, by decide⟩,⟨19158, by decide⟩,⟨19159, by decide⟩,⟨19160, by decide⟩,⟨19161, by decide⟩,⟨19162, by decide⟩]
def part5 : List (Fin 77381) := [⟨19163, by decide⟩,⟨19164, by decide⟩,⟨19165, by decide⟩,⟨19166, by decide⟩,⟨19167, by decide⟩,⟨19168, by decide⟩,⟨19169, by decide⟩,⟨19170, by decide⟩,⟨19171, by decide⟩,⟨19172, by decide⟩,⟨19173, by decide⟩,⟨19174, by decide⟩,⟨19175, by decide⟩,⟨19176, by decide⟩,⟨19177, by decide⟩,⟨19178, by decide⟩]
def part6 : List (Fin 77381) := [⟨19179, by decide⟩,⟨19180, by decide⟩,⟨19181, by decide⟩,⟨19182, by decide⟩,⟨19183, by decide⟩,⟨19184, by decide⟩,⟨19185, by decide⟩,⟨19186, by decide⟩,⟨19187, by decide⟩,⟨19188, by decide⟩,⟨19189, by decide⟩,⟨19190, by decide⟩,⟨19191, by decide⟩,⟨19192, by decide⟩,⟨19193, by decide⟩,⟨19194, by decide⟩]
def part7 : List (Fin 77381) := [⟨19195, by decide⟩,⟨19196, by decide⟩,⟨19197, by decide⟩,⟨19198, by decide⟩,⟨19199, by decide⟩,⟨19200, by decide⟩,⟨19201, by decide⟩,⟨19202, by decide⟩,⟨19203, by decide⟩,⟨19204, by decide⟩,⟨19205, by decide⟩,⟨19206, by decide⟩,⟨19207, by decide⟩,⟨19208, by decide⟩,⟨19209, by decide⟩,⟨19210, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 19083 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 19083 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_19083
