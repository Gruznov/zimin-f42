import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N21_62107`: IDs 62107 … 62234

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 62107 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N21_62107
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨62107, by decide⟩,⟨62108, by decide⟩,⟨62109, by decide⟩,⟨62110, by decide⟩,⟨62111, by decide⟩,⟨62112, by decide⟩,⟨62113, by decide⟩,⟨62114, by decide⟩,⟨62115, by decide⟩,⟨62116, by decide⟩,⟨62117, by decide⟩,⟨62118, by decide⟩,⟨62119, by decide⟩,⟨62120, by decide⟩,⟨62121, by decide⟩,⟨62122, by decide⟩]
def part1 : List (Fin 77381) := [⟨62123, by decide⟩,⟨62124, by decide⟩,⟨62125, by decide⟩,⟨62126, by decide⟩,⟨62127, by decide⟩,⟨62128, by decide⟩,⟨62129, by decide⟩,⟨62130, by decide⟩,⟨62131, by decide⟩,⟨62132, by decide⟩,⟨62133, by decide⟩,⟨62134, by decide⟩,⟨62135, by decide⟩,⟨62136, by decide⟩,⟨62137, by decide⟩,⟨62138, by decide⟩]
def part2 : List (Fin 77381) := [⟨62139, by decide⟩,⟨62140, by decide⟩,⟨62141, by decide⟩,⟨62142, by decide⟩,⟨62143, by decide⟩,⟨62144, by decide⟩,⟨62145, by decide⟩,⟨62146, by decide⟩,⟨62147, by decide⟩,⟨62148, by decide⟩,⟨62149, by decide⟩,⟨62150, by decide⟩,⟨62151, by decide⟩,⟨62152, by decide⟩,⟨62153, by decide⟩,⟨62154, by decide⟩]
def part3 : List (Fin 77381) := [⟨62155, by decide⟩,⟨62156, by decide⟩,⟨62157, by decide⟩,⟨62158, by decide⟩,⟨62159, by decide⟩,⟨62160, by decide⟩,⟨62161, by decide⟩,⟨62162, by decide⟩,⟨62163, by decide⟩,⟨62164, by decide⟩,⟨62165, by decide⟩,⟨62166, by decide⟩,⟨62167, by decide⟩,⟨62168, by decide⟩,⟨62169, by decide⟩,⟨62170, by decide⟩]
def part4 : List (Fin 77381) := [⟨62171, by decide⟩,⟨62172, by decide⟩,⟨62173, by decide⟩,⟨62174, by decide⟩,⟨62175, by decide⟩,⟨62176, by decide⟩,⟨62177, by decide⟩,⟨62178, by decide⟩,⟨62179, by decide⟩,⟨62180, by decide⟩,⟨62181, by decide⟩,⟨62182, by decide⟩,⟨62183, by decide⟩,⟨62184, by decide⟩,⟨62185, by decide⟩,⟨62186, by decide⟩]
def part5 : List (Fin 77381) := [⟨62187, by decide⟩,⟨62188, by decide⟩,⟨62189, by decide⟩,⟨62190, by decide⟩,⟨62191, by decide⟩,⟨62192, by decide⟩,⟨62193, by decide⟩,⟨62194, by decide⟩,⟨62195, by decide⟩,⟨62196, by decide⟩,⟨62197, by decide⟩,⟨62198, by decide⟩,⟨62199, by decide⟩,⟨62200, by decide⟩,⟨62201, by decide⟩,⟨62202, by decide⟩]
def part6 : List (Fin 77381) := [⟨62203, by decide⟩,⟨62204, by decide⟩,⟨62205, by decide⟩,⟨62206, by decide⟩,⟨62207, by decide⟩,⟨62208, by decide⟩,⟨62209, by decide⟩,⟨62210, by decide⟩,⟨62211, by decide⟩,⟨62212, by decide⟩,⟨62213, by decide⟩,⟨62214, by decide⟩,⟨62215, by decide⟩,⟨62216, by decide⟩,⟨62217, by decide⟩,⟨62218, by decide⟩]
def part7 : List (Fin 77381) := [⟨62219, by decide⟩,⟨62220, by decide⟩,⟨62221, by decide⟩,⟨62222, by decide⟩,⟨62223, by decide⟩,⟨62224, by decide⟩,⟨62225, by decide⟩,⟨62226, by decide⟩,⟨62227, by decide⟩,⟨62228, by decide⟩,⟨62229, by decide⟩,⟨62230, by decide⟩,⟨62231, by decide⟩,⟨62232, by decide⟩,⟨62233, by decide⟩,⟨62234, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 62107 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 62107 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N21_62107
