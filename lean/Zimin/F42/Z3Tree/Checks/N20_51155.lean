import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N20_51155`: IDs 51155 … 51282

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 51155 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N20_51155
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨51155, by decide⟩,⟨51156, by decide⟩,⟨51157, by decide⟩,⟨51158, by decide⟩,⟨51159, by decide⟩,⟨51160, by decide⟩,⟨51161, by decide⟩,⟨51162, by decide⟩,⟨51163, by decide⟩,⟨51164, by decide⟩,⟨51165, by decide⟩,⟨51166, by decide⟩,⟨51167, by decide⟩,⟨51168, by decide⟩,⟨51169, by decide⟩,⟨51170, by decide⟩]
def part1 : List (Fin 77381) := [⟨51171, by decide⟩,⟨51172, by decide⟩,⟨51173, by decide⟩,⟨51174, by decide⟩,⟨51175, by decide⟩,⟨51176, by decide⟩,⟨51177, by decide⟩,⟨51178, by decide⟩,⟨51179, by decide⟩,⟨51180, by decide⟩,⟨51181, by decide⟩,⟨51182, by decide⟩,⟨51183, by decide⟩,⟨51184, by decide⟩,⟨51185, by decide⟩,⟨51186, by decide⟩]
def part2 : List (Fin 77381) := [⟨51187, by decide⟩,⟨51188, by decide⟩,⟨51189, by decide⟩,⟨51190, by decide⟩,⟨51191, by decide⟩,⟨51192, by decide⟩,⟨51193, by decide⟩,⟨51194, by decide⟩,⟨51195, by decide⟩,⟨51196, by decide⟩,⟨51197, by decide⟩,⟨51198, by decide⟩,⟨51199, by decide⟩,⟨51200, by decide⟩,⟨51201, by decide⟩,⟨51202, by decide⟩]
def part3 : List (Fin 77381) := [⟨51203, by decide⟩,⟨51204, by decide⟩,⟨51205, by decide⟩,⟨51206, by decide⟩,⟨51207, by decide⟩,⟨51208, by decide⟩,⟨51209, by decide⟩,⟨51210, by decide⟩,⟨51211, by decide⟩,⟨51212, by decide⟩,⟨51213, by decide⟩,⟨51214, by decide⟩,⟨51215, by decide⟩,⟨51216, by decide⟩,⟨51217, by decide⟩,⟨51218, by decide⟩]
def part4 : List (Fin 77381) := [⟨51219, by decide⟩,⟨51220, by decide⟩,⟨51221, by decide⟩,⟨51222, by decide⟩,⟨51223, by decide⟩,⟨51224, by decide⟩,⟨51225, by decide⟩,⟨51226, by decide⟩,⟨51227, by decide⟩,⟨51228, by decide⟩,⟨51229, by decide⟩,⟨51230, by decide⟩,⟨51231, by decide⟩,⟨51232, by decide⟩,⟨51233, by decide⟩,⟨51234, by decide⟩]
def part5 : List (Fin 77381) := [⟨51235, by decide⟩,⟨51236, by decide⟩,⟨51237, by decide⟩,⟨51238, by decide⟩,⟨51239, by decide⟩,⟨51240, by decide⟩,⟨51241, by decide⟩,⟨51242, by decide⟩,⟨51243, by decide⟩,⟨51244, by decide⟩,⟨51245, by decide⟩,⟨51246, by decide⟩,⟨51247, by decide⟩,⟨51248, by decide⟩,⟨51249, by decide⟩,⟨51250, by decide⟩]
def part6 : List (Fin 77381) := [⟨51251, by decide⟩,⟨51252, by decide⟩,⟨51253, by decide⟩,⟨51254, by decide⟩,⟨51255, by decide⟩,⟨51256, by decide⟩,⟨51257, by decide⟩,⟨51258, by decide⟩,⟨51259, by decide⟩,⟨51260, by decide⟩,⟨51261, by decide⟩,⟨51262, by decide⟩,⟨51263, by decide⟩,⟨51264, by decide⟩,⟨51265, by decide⟩,⟨51266, by decide⟩]
def part7 : List (Fin 77381) := [⟨51267, by decide⟩,⟨51268, by decide⟩,⟨51269, by decide⟩,⟨51270, by decide⟩,⟨51271, by decide⟩,⟨51272, by decide⟩,⟨51273, by decide⟩,⟨51274, by decide⟩,⟨51275, by decide⟩,⟨51276, by decide⟩,⟨51277, by decide⟩,⟨51278, by decide⟩,⟨51279, by decide⟩,⟨51280, by decide⟩,⟨51281, by decide⟩,⟨51282, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 51155 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 51155 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N20_51155
