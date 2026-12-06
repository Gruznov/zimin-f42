import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N17_25193`: IDs 25193 … 25320

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 25193 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N17_25193
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨25193, by decide⟩,⟨25194, by decide⟩,⟨25195, by decide⟩,⟨25196, by decide⟩,⟨25197, by decide⟩,⟨25198, by decide⟩,⟨25199, by decide⟩,⟨25200, by decide⟩,⟨25201, by decide⟩,⟨25202, by decide⟩,⟨25203, by decide⟩,⟨25204, by decide⟩,⟨25205, by decide⟩,⟨25206, by decide⟩,⟨25207, by decide⟩,⟨25208, by decide⟩]
def part1 : List (Fin 77381) := [⟨25209, by decide⟩,⟨25210, by decide⟩,⟨25211, by decide⟩,⟨25212, by decide⟩,⟨25213, by decide⟩,⟨25214, by decide⟩,⟨25215, by decide⟩,⟨25216, by decide⟩,⟨25217, by decide⟩,⟨25218, by decide⟩,⟨25219, by decide⟩,⟨25220, by decide⟩,⟨25221, by decide⟩,⟨25222, by decide⟩,⟨25223, by decide⟩,⟨25224, by decide⟩]
def part2 : List (Fin 77381) := [⟨25225, by decide⟩,⟨25226, by decide⟩,⟨25227, by decide⟩,⟨25228, by decide⟩,⟨25229, by decide⟩,⟨25230, by decide⟩,⟨25231, by decide⟩,⟨25232, by decide⟩,⟨25233, by decide⟩,⟨25234, by decide⟩,⟨25235, by decide⟩,⟨25236, by decide⟩,⟨25237, by decide⟩,⟨25238, by decide⟩,⟨25239, by decide⟩,⟨25240, by decide⟩]
def part3 : List (Fin 77381) := [⟨25241, by decide⟩,⟨25242, by decide⟩,⟨25243, by decide⟩,⟨25244, by decide⟩,⟨25245, by decide⟩,⟨25246, by decide⟩,⟨25247, by decide⟩,⟨25248, by decide⟩,⟨25249, by decide⟩,⟨25250, by decide⟩,⟨25251, by decide⟩,⟨25252, by decide⟩,⟨25253, by decide⟩,⟨25254, by decide⟩,⟨25255, by decide⟩,⟨25256, by decide⟩]
def part4 : List (Fin 77381) := [⟨25257, by decide⟩,⟨25258, by decide⟩,⟨25259, by decide⟩,⟨25260, by decide⟩,⟨25261, by decide⟩,⟨25262, by decide⟩,⟨25263, by decide⟩,⟨25264, by decide⟩,⟨25265, by decide⟩,⟨25266, by decide⟩,⟨25267, by decide⟩,⟨25268, by decide⟩,⟨25269, by decide⟩,⟨25270, by decide⟩,⟨25271, by decide⟩,⟨25272, by decide⟩]
def part5 : List (Fin 77381) := [⟨25273, by decide⟩,⟨25274, by decide⟩,⟨25275, by decide⟩,⟨25276, by decide⟩,⟨25277, by decide⟩,⟨25278, by decide⟩,⟨25279, by decide⟩,⟨25280, by decide⟩,⟨25281, by decide⟩,⟨25282, by decide⟩,⟨25283, by decide⟩,⟨25284, by decide⟩,⟨25285, by decide⟩,⟨25286, by decide⟩,⟨25287, by decide⟩,⟨25288, by decide⟩]
def part6 : List (Fin 77381) := [⟨25289, by decide⟩,⟨25290, by decide⟩,⟨25291, by decide⟩,⟨25292, by decide⟩,⟨25293, by decide⟩,⟨25294, by decide⟩,⟨25295, by decide⟩,⟨25296, by decide⟩,⟨25297, by decide⟩,⟨25298, by decide⟩,⟨25299, by decide⟩,⟨25300, by decide⟩,⟨25301, by decide⟩,⟨25302, by decide⟩,⟨25303, by decide⟩,⟨25304, by decide⟩]
def part7 : List (Fin 77381) := [⟨25305, by decide⟩,⟨25306, by decide⟩,⟨25307, by decide⟩,⟨25308, by decide⟩,⟨25309, by decide⟩,⟨25310, by decide⟩,⟨25311, by decide⟩,⟨25312, by decide⟩,⟨25313, by decide⟩,⟨25314, by decide⟩,⟨25315, by decide⟩,⟨25316, by decide⟩,⟨25317, by decide⟩,⟨25318, by decide⟩,⟨25319, by decide⟩,⟨25320, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 25193 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 25193 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N17_25193
