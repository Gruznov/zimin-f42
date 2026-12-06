import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N14_10159`: IDs 10159 … 10262

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10159 104`, proved in 7 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N14_10159
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10159, by decide⟩,⟨10160, by decide⟩,⟨10161, by decide⟩,⟨10162, by decide⟩,⟨10163, by decide⟩,⟨10164, by decide⟩,⟨10165, by decide⟩,⟨10166, by decide⟩,⟨10167, by decide⟩,⟨10168, by decide⟩,⟨10169, by decide⟩,⟨10170, by decide⟩,⟨10171, by decide⟩,⟨10172, by decide⟩,⟨10173, by decide⟩,⟨10174, by decide⟩]
def part1 : List (Fin 77381) := [⟨10175, by decide⟩,⟨10176, by decide⟩,⟨10177, by decide⟩,⟨10178, by decide⟩,⟨10179, by decide⟩,⟨10180, by decide⟩,⟨10181, by decide⟩,⟨10182, by decide⟩,⟨10183, by decide⟩,⟨10184, by decide⟩,⟨10185, by decide⟩,⟨10186, by decide⟩,⟨10187, by decide⟩,⟨10188, by decide⟩,⟨10189, by decide⟩,⟨10190, by decide⟩]
def part2 : List (Fin 77381) := [⟨10191, by decide⟩,⟨10192, by decide⟩,⟨10193, by decide⟩,⟨10194, by decide⟩,⟨10195, by decide⟩,⟨10196, by decide⟩,⟨10197, by decide⟩,⟨10198, by decide⟩,⟨10199, by decide⟩,⟨10200, by decide⟩,⟨10201, by decide⟩,⟨10202, by decide⟩,⟨10203, by decide⟩,⟨10204, by decide⟩,⟨10205, by decide⟩,⟨10206, by decide⟩]
def part3 : List (Fin 77381) := [⟨10207, by decide⟩,⟨10208, by decide⟩,⟨10209, by decide⟩,⟨10210, by decide⟩,⟨10211, by decide⟩,⟨10212, by decide⟩,⟨10213, by decide⟩,⟨10214, by decide⟩,⟨10215, by decide⟩,⟨10216, by decide⟩,⟨10217, by decide⟩,⟨10218, by decide⟩,⟨10219, by decide⟩,⟨10220, by decide⟩,⟨10221, by decide⟩,⟨10222, by decide⟩]
def part4 : List (Fin 77381) := [⟨10223, by decide⟩,⟨10224, by decide⟩,⟨10225, by decide⟩,⟨10226, by decide⟩,⟨10227, by decide⟩,⟨10228, by decide⟩,⟨10229, by decide⟩,⟨10230, by decide⟩,⟨10231, by decide⟩,⟨10232, by decide⟩,⟨10233, by decide⟩,⟨10234, by decide⟩,⟨10235, by decide⟩,⟨10236, by decide⟩,⟨10237, by decide⟩,⟨10238, by decide⟩]
def part5 : List (Fin 77381) := [⟨10239, by decide⟩,⟨10240, by decide⟩,⟨10241, by decide⟩,⟨10242, by decide⟩,⟨10243, by decide⟩,⟨10244, by decide⟩,⟨10245, by decide⟩,⟨10246, by decide⟩,⟨10247, by decide⟩,⟨10248, by decide⟩,⟨10249, by decide⟩,⟨10250, by decide⟩,⟨10251, by decide⟩,⟨10252, by decide⟩,⟨10253, by decide⟩,⟨10254, by decide⟩]
def part6 : List (Fin 77381) := [⟨10255, by decide⟩,⟨10256, by decide⟩,⟨10257, by decide⟩,⟨10258, by decide⟩,⟨10259, by decide⟩,⟨10260, by decide⟩,⟨10261, by decide⟩,⟨10262, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([])))))))
theorem parts_exact : allParts = blockIds 10159 104 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10159 104) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([])))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([]))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ ([])))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ ([]))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ ([])))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ ([]))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 ([])).mpr ⟨part6_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N14_10159
