import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_11159`: IDs 11159 … 11286

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 11159 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_11159
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨11159, by decide⟩,⟨11160, by decide⟩,⟨11161, by decide⟩,⟨11162, by decide⟩,⟨11163, by decide⟩,⟨11164, by decide⟩,⟨11165, by decide⟩,⟨11166, by decide⟩,⟨11167, by decide⟩,⟨11168, by decide⟩,⟨11169, by decide⟩,⟨11170, by decide⟩,⟨11171, by decide⟩,⟨11172, by decide⟩,⟨11173, by decide⟩,⟨11174, by decide⟩]
def part1 : List (Fin 77381) := [⟨11175, by decide⟩,⟨11176, by decide⟩,⟨11177, by decide⟩,⟨11178, by decide⟩,⟨11179, by decide⟩,⟨11180, by decide⟩,⟨11181, by decide⟩,⟨11182, by decide⟩,⟨11183, by decide⟩,⟨11184, by decide⟩,⟨11185, by decide⟩,⟨11186, by decide⟩,⟨11187, by decide⟩,⟨11188, by decide⟩,⟨11189, by decide⟩,⟨11190, by decide⟩]
def part2 : List (Fin 77381) := [⟨11191, by decide⟩,⟨11192, by decide⟩,⟨11193, by decide⟩,⟨11194, by decide⟩,⟨11195, by decide⟩,⟨11196, by decide⟩,⟨11197, by decide⟩,⟨11198, by decide⟩,⟨11199, by decide⟩,⟨11200, by decide⟩,⟨11201, by decide⟩,⟨11202, by decide⟩,⟨11203, by decide⟩,⟨11204, by decide⟩,⟨11205, by decide⟩,⟨11206, by decide⟩]
def part3 : List (Fin 77381) := [⟨11207, by decide⟩,⟨11208, by decide⟩,⟨11209, by decide⟩,⟨11210, by decide⟩,⟨11211, by decide⟩,⟨11212, by decide⟩,⟨11213, by decide⟩,⟨11214, by decide⟩,⟨11215, by decide⟩,⟨11216, by decide⟩,⟨11217, by decide⟩,⟨11218, by decide⟩,⟨11219, by decide⟩,⟨11220, by decide⟩,⟨11221, by decide⟩,⟨11222, by decide⟩]
def part4 : List (Fin 77381) := [⟨11223, by decide⟩,⟨11224, by decide⟩,⟨11225, by decide⟩,⟨11226, by decide⟩,⟨11227, by decide⟩,⟨11228, by decide⟩,⟨11229, by decide⟩,⟨11230, by decide⟩,⟨11231, by decide⟩,⟨11232, by decide⟩,⟨11233, by decide⟩,⟨11234, by decide⟩,⟨11235, by decide⟩,⟨11236, by decide⟩,⟨11237, by decide⟩,⟨11238, by decide⟩]
def part5 : List (Fin 77381) := [⟨11239, by decide⟩,⟨11240, by decide⟩,⟨11241, by decide⟩,⟨11242, by decide⟩,⟨11243, by decide⟩,⟨11244, by decide⟩,⟨11245, by decide⟩,⟨11246, by decide⟩,⟨11247, by decide⟩,⟨11248, by decide⟩,⟨11249, by decide⟩,⟨11250, by decide⟩,⟨11251, by decide⟩,⟨11252, by decide⟩,⟨11253, by decide⟩,⟨11254, by decide⟩]
def part6 : List (Fin 77381) := [⟨11255, by decide⟩,⟨11256, by decide⟩,⟨11257, by decide⟩,⟨11258, by decide⟩,⟨11259, by decide⟩,⟨11260, by decide⟩,⟨11261, by decide⟩,⟨11262, by decide⟩,⟨11263, by decide⟩,⟨11264, by decide⟩,⟨11265, by decide⟩,⟨11266, by decide⟩,⟨11267, by decide⟩,⟨11268, by decide⟩,⟨11269, by decide⟩,⟨11270, by decide⟩]
def part7 : List (Fin 77381) := [⟨11271, by decide⟩,⟨11272, by decide⟩,⟨11273, by decide⟩,⟨11274, by decide⟩,⟨11275, by decide⟩,⟨11276, by decide⟩,⟨11277, by decide⟩,⟨11278, by decide⟩,⟨11279, by decide⟩,⟨11280, by decide⟩,⟨11281, by decide⟩,⟨11282, by decide⟩,⟨11283, by decide⟩,⟨11284, by decide⟩,⟨11285, by decide⟩,⟨11286, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 11159 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 11159 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_11159
