import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_23145`: IDs 23145 … 23272

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 23145 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_23145
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨23145, by decide⟩,⟨23146, by decide⟩,⟨23147, by decide⟩,⟨23148, by decide⟩,⟨23149, by decide⟩,⟨23150, by decide⟩,⟨23151, by decide⟩,⟨23152, by decide⟩,⟨23153, by decide⟩,⟨23154, by decide⟩,⟨23155, by decide⟩,⟨23156, by decide⟩,⟨23157, by decide⟩,⟨23158, by decide⟩,⟨23159, by decide⟩,⟨23160, by decide⟩]
def part1 : List (Fin 77381) := [⟨23161, by decide⟩,⟨23162, by decide⟩,⟨23163, by decide⟩,⟨23164, by decide⟩,⟨23165, by decide⟩,⟨23166, by decide⟩,⟨23167, by decide⟩,⟨23168, by decide⟩,⟨23169, by decide⟩,⟨23170, by decide⟩,⟨23171, by decide⟩,⟨23172, by decide⟩,⟨23173, by decide⟩,⟨23174, by decide⟩,⟨23175, by decide⟩,⟨23176, by decide⟩]
def part2 : List (Fin 77381) := [⟨23177, by decide⟩,⟨23178, by decide⟩,⟨23179, by decide⟩,⟨23180, by decide⟩,⟨23181, by decide⟩,⟨23182, by decide⟩,⟨23183, by decide⟩,⟨23184, by decide⟩,⟨23185, by decide⟩,⟨23186, by decide⟩,⟨23187, by decide⟩,⟨23188, by decide⟩,⟨23189, by decide⟩,⟨23190, by decide⟩,⟨23191, by decide⟩,⟨23192, by decide⟩]
def part3 : List (Fin 77381) := [⟨23193, by decide⟩,⟨23194, by decide⟩,⟨23195, by decide⟩,⟨23196, by decide⟩,⟨23197, by decide⟩,⟨23198, by decide⟩,⟨23199, by decide⟩,⟨23200, by decide⟩,⟨23201, by decide⟩,⟨23202, by decide⟩,⟨23203, by decide⟩,⟨23204, by decide⟩,⟨23205, by decide⟩,⟨23206, by decide⟩,⟨23207, by decide⟩,⟨23208, by decide⟩]
def part4 : List (Fin 77381) := [⟨23209, by decide⟩,⟨23210, by decide⟩,⟨23211, by decide⟩,⟨23212, by decide⟩,⟨23213, by decide⟩,⟨23214, by decide⟩,⟨23215, by decide⟩,⟨23216, by decide⟩,⟨23217, by decide⟩,⟨23218, by decide⟩,⟨23219, by decide⟩,⟨23220, by decide⟩,⟨23221, by decide⟩,⟨23222, by decide⟩,⟨23223, by decide⟩,⟨23224, by decide⟩]
def part5 : List (Fin 77381) := [⟨23225, by decide⟩,⟨23226, by decide⟩,⟨23227, by decide⟩,⟨23228, by decide⟩,⟨23229, by decide⟩,⟨23230, by decide⟩,⟨23231, by decide⟩,⟨23232, by decide⟩,⟨23233, by decide⟩,⟨23234, by decide⟩,⟨23235, by decide⟩,⟨23236, by decide⟩,⟨23237, by decide⟩,⟨23238, by decide⟩,⟨23239, by decide⟩,⟨23240, by decide⟩]
def part6 : List (Fin 77381) := [⟨23241, by decide⟩,⟨23242, by decide⟩,⟨23243, by decide⟩,⟨23244, by decide⟩,⟨23245, by decide⟩,⟨23246, by decide⟩,⟨23247, by decide⟩,⟨23248, by decide⟩,⟨23249, by decide⟩,⟨23250, by decide⟩,⟨23251, by decide⟩,⟨23252, by decide⟩,⟨23253, by decide⟩,⟨23254, by decide⟩,⟨23255, by decide⟩,⟨23256, by decide⟩]
def part7 : List (Fin 77381) := [⟨23257, by decide⟩,⟨23258, by decide⟩,⟨23259, by decide⟩,⟨23260, by decide⟩,⟨23261, by decide⟩,⟨23262, by decide⟩,⟨23263, by decide⟩,⟨23264, by decide⟩,⟨23265, by decide⟩,⟨23266, by decide⟩,⟨23267, by decide⟩,⟨23268, by decide⟩,⟨23269, by decide⟩,⟨23270, by decide⟩,⟨23271, by decide⟩,⟨23272, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 23145 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 23145 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_23145
