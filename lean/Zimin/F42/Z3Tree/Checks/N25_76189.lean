import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N25_76189`: IDs 76189 … 76316

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 76189 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N25_76189
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨76189, by decide⟩,⟨76190, by decide⟩,⟨76191, by decide⟩,⟨76192, by decide⟩,⟨76193, by decide⟩,⟨76194, by decide⟩,⟨76195, by decide⟩,⟨76196, by decide⟩,⟨76197, by decide⟩,⟨76198, by decide⟩,⟨76199, by decide⟩,⟨76200, by decide⟩,⟨76201, by decide⟩,⟨76202, by decide⟩,⟨76203, by decide⟩,⟨76204, by decide⟩]
def part1 : List (Fin 77381) := [⟨76205, by decide⟩,⟨76206, by decide⟩,⟨76207, by decide⟩,⟨76208, by decide⟩,⟨76209, by decide⟩,⟨76210, by decide⟩,⟨76211, by decide⟩,⟨76212, by decide⟩,⟨76213, by decide⟩,⟨76214, by decide⟩,⟨76215, by decide⟩,⟨76216, by decide⟩,⟨76217, by decide⟩,⟨76218, by decide⟩,⟨76219, by decide⟩,⟨76220, by decide⟩]
def part2 : List (Fin 77381) := [⟨76221, by decide⟩,⟨76222, by decide⟩,⟨76223, by decide⟩,⟨76224, by decide⟩,⟨76225, by decide⟩,⟨76226, by decide⟩,⟨76227, by decide⟩,⟨76228, by decide⟩,⟨76229, by decide⟩,⟨76230, by decide⟩,⟨76231, by decide⟩,⟨76232, by decide⟩,⟨76233, by decide⟩,⟨76234, by decide⟩,⟨76235, by decide⟩,⟨76236, by decide⟩]
def part3 : List (Fin 77381) := [⟨76237, by decide⟩,⟨76238, by decide⟩,⟨76239, by decide⟩,⟨76240, by decide⟩,⟨76241, by decide⟩,⟨76242, by decide⟩,⟨76243, by decide⟩,⟨76244, by decide⟩,⟨76245, by decide⟩,⟨76246, by decide⟩,⟨76247, by decide⟩,⟨76248, by decide⟩,⟨76249, by decide⟩,⟨76250, by decide⟩,⟨76251, by decide⟩,⟨76252, by decide⟩]
def part4 : List (Fin 77381) := [⟨76253, by decide⟩,⟨76254, by decide⟩,⟨76255, by decide⟩,⟨76256, by decide⟩,⟨76257, by decide⟩,⟨76258, by decide⟩,⟨76259, by decide⟩,⟨76260, by decide⟩,⟨76261, by decide⟩,⟨76262, by decide⟩,⟨76263, by decide⟩,⟨76264, by decide⟩,⟨76265, by decide⟩,⟨76266, by decide⟩,⟨76267, by decide⟩,⟨76268, by decide⟩]
def part5 : List (Fin 77381) := [⟨76269, by decide⟩,⟨76270, by decide⟩,⟨76271, by decide⟩,⟨76272, by decide⟩,⟨76273, by decide⟩,⟨76274, by decide⟩,⟨76275, by decide⟩,⟨76276, by decide⟩,⟨76277, by decide⟩,⟨76278, by decide⟩,⟨76279, by decide⟩,⟨76280, by decide⟩,⟨76281, by decide⟩,⟨76282, by decide⟩,⟨76283, by decide⟩,⟨76284, by decide⟩]
def part6 : List (Fin 77381) := [⟨76285, by decide⟩,⟨76286, by decide⟩,⟨76287, by decide⟩,⟨76288, by decide⟩,⟨76289, by decide⟩,⟨76290, by decide⟩,⟨76291, by decide⟩,⟨76292, by decide⟩,⟨76293, by decide⟩,⟨76294, by decide⟩,⟨76295, by decide⟩,⟨76296, by decide⟩,⟨76297, by decide⟩,⟨76298, by decide⟩,⟨76299, by decide⟩,⟨76300, by decide⟩]
def part7 : List (Fin 77381) := [⟨76301, by decide⟩,⟨76302, by decide⟩,⟨76303, by decide⟩,⟨76304, by decide⟩,⟨76305, by decide⟩,⟨76306, by decide⟩,⟨76307, by decide⟩,⟨76308, by decide⟩,⟨76309, by decide⟩,⟨76310, by decide⟩,⟨76311, by decide⟩,⟨76312, by decide⟩,⟨76313, by decide⟩,⟨76314, by decide⟩,⟨76315, by decide⟩,⟨76316, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 76189 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 76189 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N25_76189
