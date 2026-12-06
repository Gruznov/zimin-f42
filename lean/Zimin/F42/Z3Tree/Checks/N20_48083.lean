import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_48083`: IDs 48083 … 48210

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 48083 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_48083
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨48083, by decide⟩,⟨48084, by decide⟩,⟨48085, by decide⟩,⟨48086, by decide⟩,⟨48087, by decide⟩,⟨48088, by decide⟩,⟨48089, by decide⟩,⟨48090, by decide⟩,⟨48091, by decide⟩,⟨48092, by decide⟩,⟨48093, by decide⟩,⟨48094, by decide⟩,⟨48095, by decide⟩,⟨48096, by decide⟩,⟨48097, by decide⟩,⟨48098, by decide⟩]
def part1 : List (Fin 77381) := [⟨48099, by decide⟩,⟨48100, by decide⟩,⟨48101, by decide⟩,⟨48102, by decide⟩,⟨48103, by decide⟩,⟨48104, by decide⟩,⟨48105, by decide⟩,⟨48106, by decide⟩,⟨48107, by decide⟩,⟨48108, by decide⟩,⟨48109, by decide⟩,⟨48110, by decide⟩,⟨48111, by decide⟩,⟨48112, by decide⟩,⟨48113, by decide⟩,⟨48114, by decide⟩]
def part2 : List (Fin 77381) := [⟨48115, by decide⟩,⟨48116, by decide⟩,⟨48117, by decide⟩,⟨48118, by decide⟩,⟨48119, by decide⟩,⟨48120, by decide⟩,⟨48121, by decide⟩,⟨48122, by decide⟩,⟨48123, by decide⟩,⟨48124, by decide⟩,⟨48125, by decide⟩,⟨48126, by decide⟩,⟨48127, by decide⟩,⟨48128, by decide⟩,⟨48129, by decide⟩,⟨48130, by decide⟩]
def part3 : List (Fin 77381) := [⟨48131, by decide⟩,⟨48132, by decide⟩,⟨48133, by decide⟩,⟨48134, by decide⟩,⟨48135, by decide⟩,⟨48136, by decide⟩,⟨48137, by decide⟩,⟨48138, by decide⟩,⟨48139, by decide⟩,⟨48140, by decide⟩,⟨48141, by decide⟩,⟨48142, by decide⟩,⟨48143, by decide⟩,⟨48144, by decide⟩,⟨48145, by decide⟩,⟨48146, by decide⟩]
def part4 : List (Fin 77381) := [⟨48147, by decide⟩,⟨48148, by decide⟩,⟨48149, by decide⟩,⟨48150, by decide⟩,⟨48151, by decide⟩,⟨48152, by decide⟩,⟨48153, by decide⟩,⟨48154, by decide⟩,⟨48155, by decide⟩,⟨48156, by decide⟩,⟨48157, by decide⟩,⟨48158, by decide⟩,⟨48159, by decide⟩,⟨48160, by decide⟩,⟨48161, by decide⟩,⟨48162, by decide⟩]
def part5 : List (Fin 77381) := [⟨48163, by decide⟩,⟨48164, by decide⟩,⟨48165, by decide⟩,⟨48166, by decide⟩,⟨48167, by decide⟩,⟨48168, by decide⟩,⟨48169, by decide⟩,⟨48170, by decide⟩,⟨48171, by decide⟩,⟨48172, by decide⟩,⟨48173, by decide⟩,⟨48174, by decide⟩,⟨48175, by decide⟩,⟨48176, by decide⟩,⟨48177, by decide⟩,⟨48178, by decide⟩]
def part6 : List (Fin 77381) := [⟨48179, by decide⟩,⟨48180, by decide⟩,⟨48181, by decide⟩,⟨48182, by decide⟩,⟨48183, by decide⟩,⟨48184, by decide⟩,⟨48185, by decide⟩,⟨48186, by decide⟩,⟨48187, by decide⟩,⟨48188, by decide⟩,⟨48189, by decide⟩,⟨48190, by decide⟩,⟨48191, by decide⟩,⟨48192, by decide⟩,⟨48193, by decide⟩,⟨48194, by decide⟩]
def part7 : List (Fin 77381) := [⟨48195, by decide⟩,⟨48196, by decide⟩,⟨48197, by decide⟩,⟨48198, by decide⟩,⟨48199, by decide⟩,⟨48200, by decide⟩,⟨48201, by decide⟩,⟨48202, by decide⟩,⟨48203, by decide⟩,⟨48204, by decide⟩,⟨48205, by decide⟩,⟨48206, by decide⟩,⟨48207, by decide⟩,⟨48208, by decide⟩,⟨48209, by decide⟩,⟨48210, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 48083 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 48083 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_48083
