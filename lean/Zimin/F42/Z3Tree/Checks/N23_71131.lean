import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N23_71131`: IDs 71131 … 71258

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 71131 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N23_71131
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨71131, by decide⟩,⟨71132, by decide⟩,⟨71133, by decide⟩,⟨71134, by decide⟩,⟨71135, by decide⟩,⟨71136, by decide⟩,⟨71137, by decide⟩,⟨71138, by decide⟩,⟨71139, by decide⟩,⟨71140, by decide⟩,⟨71141, by decide⟩,⟨71142, by decide⟩,⟨71143, by decide⟩,⟨71144, by decide⟩,⟨71145, by decide⟩,⟨71146, by decide⟩]
def part1 : List (Fin 77381) := [⟨71147, by decide⟩,⟨71148, by decide⟩,⟨71149, by decide⟩,⟨71150, by decide⟩,⟨71151, by decide⟩,⟨71152, by decide⟩,⟨71153, by decide⟩,⟨71154, by decide⟩,⟨71155, by decide⟩,⟨71156, by decide⟩,⟨71157, by decide⟩,⟨71158, by decide⟩,⟨71159, by decide⟩,⟨71160, by decide⟩,⟨71161, by decide⟩,⟨71162, by decide⟩]
def part2 : List (Fin 77381) := [⟨71163, by decide⟩,⟨71164, by decide⟩,⟨71165, by decide⟩,⟨71166, by decide⟩,⟨71167, by decide⟩,⟨71168, by decide⟩,⟨71169, by decide⟩,⟨71170, by decide⟩,⟨71171, by decide⟩,⟨71172, by decide⟩,⟨71173, by decide⟩,⟨71174, by decide⟩,⟨71175, by decide⟩,⟨71176, by decide⟩,⟨71177, by decide⟩,⟨71178, by decide⟩]
def part3 : List (Fin 77381) := [⟨71179, by decide⟩,⟨71180, by decide⟩,⟨71181, by decide⟩,⟨71182, by decide⟩,⟨71183, by decide⟩,⟨71184, by decide⟩,⟨71185, by decide⟩,⟨71186, by decide⟩,⟨71187, by decide⟩,⟨71188, by decide⟩,⟨71189, by decide⟩,⟨71190, by decide⟩,⟨71191, by decide⟩,⟨71192, by decide⟩,⟨71193, by decide⟩,⟨71194, by decide⟩]
def part4 : List (Fin 77381) := [⟨71195, by decide⟩,⟨71196, by decide⟩,⟨71197, by decide⟩,⟨71198, by decide⟩,⟨71199, by decide⟩,⟨71200, by decide⟩,⟨71201, by decide⟩,⟨71202, by decide⟩,⟨71203, by decide⟩,⟨71204, by decide⟩,⟨71205, by decide⟩,⟨71206, by decide⟩,⟨71207, by decide⟩,⟨71208, by decide⟩,⟨71209, by decide⟩,⟨71210, by decide⟩]
def part5 : List (Fin 77381) := [⟨71211, by decide⟩,⟨71212, by decide⟩,⟨71213, by decide⟩,⟨71214, by decide⟩,⟨71215, by decide⟩,⟨71216, by decide⟩,⟨71217, by decide⟩,⟨71218, by decide⟩,⟨71219, by decide⟩,⟨71220, by decide⟩,⟨71221, by decide⟩,⟨71222, by decide⟩,⟨71223, by decide⟩,⟨71224, by decide⟩,⟨71225, by decide⟩,⟨71226, by decide⟩]
def part6 : List (Fin 77381) := [⟨71227, by decide⟩,⟨71228, by decide⟩,⟨71229, by decide⟩,⟨71230, by decide⟩,⟨71231, by decide⟩,⟨71232, by decide⟩,⟨71233, by decide⟩,⟨71234, by decide⟩,⟨71235, by decide⟩,⟨71236, by decide⟩,⟨71237, by decide⟩,⟨71238, by decide⟩,⟨71239, by decide⟩,⟨71240, by decide⟩,⟨71241, by decide⟩,⟨71242, by decide⟩]
def part7 : List (Fin 77381) := [⟨71243, by decide⟩,⟨71244, by decide⟩,⟨71245, by decide⟩,⟨71246, by decide⟩,⟨71247, by decide⟩,⟨71248, by decide⟩,⟨71249, by decide⟩,⟨71250, by decide⟩,⟨71251, by decide⟩,⟨71252, by decide⟩,⟨71253, by decide⟩,⟨71254, by decide⟩,⟨71255, by decide⟩,⟨71256, by decide⟩,⟨71257, by decide⟩,⟨71258, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 71131 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 71131 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N23_71131
