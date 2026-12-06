import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N18_34145`: IDs 34145 … 34272

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 34145 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N18_34145
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨34145, by decide⟩,⟨34146, by decide⟩,⟨34147, by decide⟩,⟨34148, by decide⟩,⟨34149, by decide⟩,⟨34150, by decide⟩,⟨34151, by decide⟩,⟨34152, by decide⟩,⟨34153, by decide⟩,⟨34154, by decide⟩,⟨34155, by decide⟩,⟨34156, by decide⟩,⟨34157, by decide⟩,⟨34158, by decide⟩,⟨34159, by decide⟩,⟨34160, by decide⟩]
def part1 : List (Fin 77381) := [⟨34161, by decide⟩,⟨34162, by decide⟩,⟨34163, by decide⟩,⟨34164, by decide⟩,⟨34165, by decide⟩,⟨34166, by decide⟩,⟨34167, by decide⟩,⟨34168, by decide⟩,⟨34169, by decide⟩,⟨34170, by decide⟩,⟨34171, by decide⟩,⟨34172, by decide⟩,⟨34173, by decide⟩,⟨34174, by decide⟩,⟨34175, by decide⟩,⟨34176, by decide⟩]
def part2 : List (Fin 77381) := [⟨34177, by decide⟩,⟨34178, by decide⟩,⟨34179, by decide⟩,⟨34180, by decide⟩,⟨34181, by decide⟩,⟨34182, by decide⟩,⟨34183, by decide⟩,⟨34184, by decide⟩,⟨34185, by decide⟩,⟨34186, by decide⟩,⟨34187, by decide⟩,⟨34188, by decide⟩,⟨34189, by decide⟩,⟨34190, by decide⟩,⟨34191, by decide⟩,⟨34192, by decide⟩]
def part3 : List (Fin 77381) := [⟨34193, by decide⟩,⟨34194, by decide⟩,⟨34195, by decide⟩,⟨34196, by decide⟩,⟨34197, by decide⟩,⟨34198, by decide⟩,⟨34199, by decide⟩,⟨34200, by decide⟩,⟨34201, by decide⟩,⟨34202, by decide⟩,⟨34203, by decide⟩,⟨34204, by decide⟩,⟨34205, by decide⟩,⟨34206, by decide⟩,⟨34207, by decide⟩,⟨34208, by decide⟩]
def part4 : List (Fin 77381) := [⟨34209, by decide⟩,⟨34210, by decide⟩,⟨34211, by decide⟩,⟨34212, by decide⟩,⟨34213, by decide⟩,⟨34214, by decide⟩,⟨34215, by decide⟩,⟨34216, by decide⟩,⟨34217, by decide⟩,⟨34218, by decide⟩,⟨34219, by decide⟩,⟨34220, by decide⟩,⟨34221, by decide⟩,⟨34222, by decide⟩,⟨34223, by decide⟩,⟨34224, by decide⟩]
def part5 : List (Fin 77381) := [⟨34225, by decide⟩,⟨34226, by decide⟩,⟨34227, by decide⟩,⟨34228, by decide⟩,⟨34229, by decide⟩,⟨34230, by decide⟩,⟨34231, by decide⟩,⟨34232, by decide⟩,⟨34233, by decide⟩,⟨34234, by decide⟩,⟨34235, by decide⟩,⟨34236, by decide⟩,⟨34237, by decide⟩,⟨34238, by decide⟩,⟨34239, by decide⟩,⟨34240, by decide⟩]
def part6 : List (Fin 77381) := [⟨34241, by decide⟩,⟨34242, by decide⟩,⟨34243, by decide⟩,⟨34244, by decide⟩,⟨34245, by decide⟩,⟨34246, by decide⟩,⟨34247, by decide⟩,⟨34248, by decide⟩,⟨34249, by decide⟩,⟨34250, by decide⟩,⟨34251, by decide⟩,⟨34252, by decide⟩,⟨34253, by decide⟩,⟨34254, by decide⟩,⟨34255, by decide⟩,⟨34256, by decide⟩]
def part7 : List (Fin 77381) := [⟨34257, by decide⟩,⟨34258, by decide⟩,⟨34259, by decide⟩,⟨34260, by decide⟩,⟨34261, by decide⟩,⟨34262, by decide⟩,⟨34263, by decide⟩,⟨34264, by decide⟩,⟨34265, by decide⟩,⟨34266, by decide⟩,⟨34267, by decide⟩,⟨34268, by decide⟩,⟨34269, by decide⟩,⟨34270, by decide⟩,⟨34271, by decide⟩,⟨34272, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 34145 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 34145 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N18_34145
