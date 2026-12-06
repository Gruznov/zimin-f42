import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_65091`: IDs 65091 … 65218

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 65091 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_65091
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨65091, by decide⟩,⟨65092, by decide⟩,⟨65093, by decide⟩,⟨65094, by decide⟩,⟨65095, by decide⟩,⟨65096, by decide⟩,⟨65097, by decide⟩,⟨65098, by decide⟩,⟨65099, by decide⟩,⟨65100, by decide⟩,⟨65101, by decide⟩,⟨65102, by decide⟩,⟨65103, by decide⟩,⟨65104, by decide⟩,⟨65105, by decide⟩,⟨65106, by decide⟩]
def part1 : List (Fin 77381) := [⟨65107, by decide⟩,⟨65108, by decide⟩,⟨65109, by decide⟩,⟨65110, by decide⟩,⟨65111, by decide⟩,⟨65112, by decide⟩,⟨65113, by decide⟩,⟨65114, by decide⟩,⟨65115, by decide⟩,⟨65116, by decide⟩,⟨65117, by decide⟩,⟨65118, by decide⟩,⟨65119, by decide⟩,⟨65120, by decide⟩,⟨65121, by decide⟩,⟨65122, by decide⟩]
def part2 : List (Fin 77381) := [⟨65123, by decide⟩,⟨65124, by decide⟩,⟨65125, by decide⟩,⟨65126, by decide⟩,⟨65127, by decide⟩,⟨65128, by decide⟩,⟨65129, by decide⟩,⟨65130, by decide⟩,⟨65131, by decide⟩,⟨65132, by decide⟩,⟨65133, by decide⟩,⟨65134, by decide⟩,⟨65135, by decide⟩,⟨65136, by decide⟩,⟨65137, by decide⟩,⟨65138, by decide⟩]
def part3 : List (Fin 77381) := [⟨65139, by decide⟩,⟨65140, by decide⟩,⟨65141, by decide⟩,⟨65142, by decide⟩,⟨65143, by decide⟩,⟨65144, by decide⟩,⟨65145, by decide⟩,⟨65146, by decide⟩,⟨65147, by decide⟩,⟨65148, by decide⟩,⟨65149, by decide⟩,⟨65150, by decide⟩,⟨65151, by decide⟩,⟨65152, by decide⟩,⟨65153, by decide⟩,⟨65154, by decide⟩]
def part4 : List (Fin 77381) := [⟨65155, by decide⟩,⟨65156, by decide⟩,⟨65157, by decide⟩,⟨65158, by decide⟩,⟨65159, by decide⟩,⟨65160, by decide⟩,⟨65161, by decide⟩,⟨65162, by decide⟩,⟨65163, by decide⟩,⟨65164, by decide⟩,⟨65165, by decide⟩,⟨65166, by decide⟩,⟨65167, by decide⟩,⟨65168, by decide⟩,⟨65169, by decide⟩,⟨65170, by decide⟩]
def part5 : List (Fin 77381) := [⟨65171, by decide⟩,⟨65172, by decide⟩,⟨65173, by decide⟩,⟨65174, by decide⟩,⟨65175, by decide⟩,⟨65176, by decide⟩,⟨65177, by decide⟩,⟨65178, by decide⟩,⟨65179, by decide⟩,⟨65180, by decide⟩,⟨65181, by decide⟩,⟨65182, by decide⟩,⟨65183, by decide⟩,⟨65184, by decide⟩,⟨65185, by decide⟩,⟨65186, by decide⟩]
def part6 : List (Fin 77381) := [⟨65187, by decide⟩,⟨65188, by decide⟩,⟨65189, by decide⟩,⟨65190, by decide⟩,⟨65191, by decide⟩,⟨65192, by decide⟩,⟨65193, by decide⟩,⟨65194, by decide⟩,⟨65195, by decide⟩,⟨65196, by decide⟩,⟨65197, by decide⟩,⟨65198, by decide⟩,⟨65199, by decide⟩,⟨65200, by decide⟩,⟨65201, by decide⟩,⟨65202, by decide⟩]
def part7 : List (Fin 77381) := [⟨65203, by decide⟩,⟨65204, by decide⟩,⟨65205, by decide⟩,⟨65206, by decide⟩,⟨65207, by decide⟩,⟨65208, by decide⟩,⟨65209, by decide⟩,⟨65210, by decide⟩,⟨65211, by decide⟩,⟨65212, by decide⟩,⟨65213, by decide⟩,⟨65214, by decide⟩,⟨65215, by decide⟩,⟨65216, by decide⟩,⟨65217, by decide⟩,⟨65218, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 65091 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 65091 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_65091
