import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N16_16139`: IDs 16139 … 16266

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 16139 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N16_16139
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨16139, by decide⟩,⟨16140, by decide⟩,⟨16141, by decide⟩,⟨16142, by decide⟩,⟨16143, by decide⟩,⟨16144, by decide⟩,⟨16145, by decide⟩,⟨16146, by decide⟩,⟨16147, by decide⟩,⟨16148, by decide⟩,⟨16149, by decide⟩,⟨16150, by decide⟩,⟨16151, by decide⟩,⟨16152, by decide⟩,⟨16153, by decide⟩,⟨16154, by decide⟩]
def part1 : List (Fin 77381) := [⟨16155, by decide⟩,⟨16156, by decide⟩,⟨16157, by decide⟩,⟨16158, by decide⟩,⟨16159, by decide⟩,⟨16160, by decide⟩,⟨16161, by decide⟩,⟨16162, by decide⟩,⟨16163, by decide⟩,⟨16164, by decide⟩,⟨16165, by decide⟩,⟨16166, by decide⟩,⟨16167, by decide⟩,⟨16168, by decide⟩,⟨16169, by decide⟩,⟨16170, by decide⟩]
def part2 : List (Fin 77381) := [⟨16171, by decide⟩,⟨16172, by decide⟩,⟨16173, by decide⟩,⟨16174, by decide⟩,⟨16175, by decide⟩,⟨16176, by decide⟩,⟨16177, by decide⟩,⟨16178, by decide⟩,⟨16179, by decide⟩,⟨16180, by decide⟩,⟨16181, by decide⟩,⟨16182, by decide⟩,⟨16183, by decide⟩,⟨16184, by decide⟩,⟨16185, by decide⟩,⟨16186, by decide⟩]
def part3 : List (Fin 77381) := [⟨16187, by decide⟩,⟨16188, by decide⟩,⟨16189, by decide⟩,⟨16190, by decide⟩,⟨16191, by decide⟩,⟨16192, by decide⟩,⟨16193, by decide⟩,⟨16194, by decide⟩,⟨16195, by decide⟩,⟨16196, by decide⟩,⟨16197, by decide⟩,⟨16198, by decide⟩,⟨16199, by decide⟩,⟨16200, by decide⟩,⟨16201, by decide⟩,⟨16202, by decide⟩]
def part4 : List (Fin 77381) := [⟨16203, by decide⟩,⟨16204, by decide⟩,⟨16205, by decide⟩,⟨16206, by decide⟩,⟨16207, by decide⟩,⟨16208, by decide⟩,⟨16209, by decide⟩,⟨16210, by decide⟩,⟨16211, by decide⟩,⟨16212, by decide⟩,⟨16213, by decide⟩,⟨16214, by decide⟩,⟨16215, by decide⟩,⟨16216, by decide⟩,⟨16217, by decide⟩,⟨16218, by decide⟩]
def part5 : List (Fin 77381) := [⟨16219, by decide⟩,⟨16220, by decide⟩,⟨16221, by decide⟩,⟨16222, by decide⟩,⟨16223, by decide⟩,⟨16224, by decide⟩,⟨16225, by decide⟩,⟨16226, by decide⟩,⟨16227, by decide⟩,⟨16228, by decide⟩,⟨16229, by decide⟩,⟨16230, by decide⟩,⟨16231, by decide⟩,⟨16232, by decide⟩,⟨16233, by decide⟩,⟨16234, by decide⟩]
def part6 : List (Fin 77381) := [⟨16235, by decide⟩,⟨16236, by decide⟩,⟨16237, by decide⟩,⟨16238, by decide⟩,⟨16239, by decide⟩,⟨16240, by decide⟩,⟨16241, by decide⟩,⟨16242, by decide⟩,⟨16243, by decide⟩,⟨16244, by decide⟩,⟨16245, by decide⟩,⟨16246, by decide⟩,⟨16247, by decide⟩,⟨16248, by decide⟩,⟨16249, by decide⟩,⟨16250, by decide⟩]
def part7 : List (Fin 77381) := [⟨16251, by decide⟩,⟨16252, by decide⟩,⟨16253, by decide⟩,⟨16254, by decide⟩,⟨16255, by decide⟩,⟨16256, by decide⟩,⟨16257, by decide⟩,⟨16258, by decide⟩,⟨16259, by decide⟩,⟨16260, by decide⟩,⟨16261, by decide⟩,⟨16262, by decide⟩,⟨16263, by decide⟩,⟨16264, by decide⟩,⟨16265, by decide⟩,⟨16266, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 16139 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 16139 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N16_16139
