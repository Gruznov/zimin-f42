import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N22_67139`: IDs 67139 … 67266

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 67139 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N22_67139
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨67139, by decide⟩,⟨67140, by decide⟩,⟨67141, by decide⟩,⟨67142, by decide⟩,⟨67143, by decide⟩,⟨67144, by decide⟩,⟨67145, by decide⟩,⟨67146, by decide⟩,⟨67147, by decide⟩,⟨67148, by decide⟩,⟨67149, by decide⟩,⟨67150, by decide⟩,⟨67151, by decide⟩,⟨67152, by decide⟩,⟨67153, by decide⟩,⟨67154, by decide⟩]
def part1 : List (Fin 77381) := [⟨67155, by decide⟩,⟨67156, by decide⟩,⟨67157, by decide⟩,⟨67158, by decide⟩,⟨67159, by decide⟩,⟨67160, by decide⟩,⟨67161, by decide⟩,⟨67162, by decide⟩,⟨67163, by decide⟩,⟨67164, by decide⟩,⟨67165, by decide⟩,⟨67166, by decide⟩,⟨67167, by decide⟩,⟨67168, by decide⟩,⟨67169, by decide⟩,⟨67170, by decide⟩]
def part2 : List (Fin 77381) := [⟨67171, by decide⟩,⟨67172, by decide⟩,⟨67173, by decide⟩,⟨67174, by decide⟩,⟨67175, by decide⟩,⟨67176, by decide⟩,⟨67177, by decide⟩,⟨67178, by decide⟩,⟨67179, by decide⟩,⟨67180, by decide⟩,⟨67181, by decide⟩,⟨67182, by decide⟩,⟨67183, by decide⟩,⟨67184, by decide⟩,⟨67185, by decide⟩,⟨67186, by decide⟩]
def part3 : List (Fin 77381) := [⟨67187, by decide⟩,⟨67188, by decide⟩,⟨67189, by decide⟩,⟨67190, by decide⟩,⟨67191, by decide⟩,⟨67192, by decide⟩,⟨67193, by decide⟩,⟨67194, by decide⟩,⟨67195, by decide⟩,⟨67196, by decide⟩,⟨67197, by decide⟩,⟨67198, by decide⟩,⟨67199, by decide⟩,⟨67200, by decide⟩,⟨67201, by decide⟩,⟨67202, by decide⟩]
def part4 : List (Fin 77381) := [⟨67203, by decide⟩,⟨67204, by decide⟩,⟨67205, by decide⟩,⟨67206, by decide⟩,⟨67207, by decide⟩,⟨67208, by decide⟩,⟨67209, by decide⟩,⟨67210, by decide⟩,⟨67211, by decide⟩,⟨67212, by decide⟩,⟨67213, by decide⟩,⟨67214, by decide⟩,⟨67215, by decide⟩,⟨67216, by decide⟩,⟨67217, by decide⟩,⟨67218, by decide⟩]
def part5 : List (Fin 77381) := [⟨67219, by decide⟩,⟨67220, by decide⟩,⟨67221, by decide⟩,⟨67222, by decide⟩,⟨67223, by decide⟩,⟨67224, by decide⟩,⟨67225, by decide⟩,⟨67226, by decide⟩,⟨67227, by decide⟩,⟨67228, by decide⟩,⟨67229, by decide⟩,⟨67230, by decide⟩,⟨67231, by decide⟩,⟨67232, by decide⟩,⟨67233, by decide⟩,⟨67234, by decide⟩]
def part6 : List (Fin 77381) := [⟨67235, by decide⟩,⟨67236, by decide⟩,⟨67237, by decide⟩,⟨67238, by decide⟩,⟨67239, by decide⟩,⟨67240, by decide⟩,⟨67241, by decide⟩,⟨67242, by decide⟩,⟨67243, by decide⟩,⟨67244, by decide⟩,⟨67245, by decide⟩,⟨67246, by decide⟩,⟨67247, by decide⟩,⟨67248, by decide⟩,⟨67249, by decide⟩,⟨67250, by decide⟩]
def part7 : List (Fin 77381) := [⟨67251, by decide⟩,⟨67252, by decide⟩,⟨67253, by decide⟩,⟨67254, by decide⟩,⟨67255, by decide⟩,⟨67256, by decide⟩,⟨67257, by decide⟩,⟨67258, by decide⟩,⟨67259, by decide⟩,⟨67260, by decide⟩,⟨67261, by decide⟩,⟨67262, by decide⟩,⟨67263, by decide⟩,⟨67264, by decide⟩,⟨67265, by decide⟩,⟨67266, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 67139 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 67139 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N22_67139
