import Zimin.F42.Z3Full.Table303

/-!
# Full tree — node checks `N15_10263`: IDs 10263 … 10390

`chunk_checked` is `nodeChecks` on the full table `rows303`/`tails303` over `blockIds 10263 128`, proved in 8 explicit
parts of at most 16 IDs by `decide +kernel` (kernel reduction only; no native evaluation) and composed with
`nodeChecks_append`. The module opens `Z3Full`, the namespace of `rows303`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.N15_10263
open Words Z3Core Z3Table Z3Prefix Z3Full

def part0 : List (Fin 77381) := [⟨10263, by decide⟩,⟨10264, by decide⟩,⟨10265, by decide⟩,⟨10266, by decide⟩,⟨10267, by decide⟩,⟨10268, by decide⟩,⟨10269, by decide⟩,⟨10270, by decide⟩,⟨10271, by decide⟩,⟨10272, by decide⟩,⟨10273, by decide⟩,⟨10274, by decide⟩,⟨10275, by decide⟩,⟨10276, by decide⟩,⟨10277, by decide⟩,⟨10278, by decide⟩]
def part1 : List (Fin 77381) := [⟨10279, by decide⟩,⟨10280, by decide⟩,⟨10281, by decide⟩,⟨10282, by decide⟩,⟨10283, by decide⟩,⟨10284, by decide⟩,⟨10285, by decide⟩,⟨10286, by decide⟩,⟨10287, by decide⟩,⟨10288, by decide⟩,⟨10289, by decide⟩,⟨10290, by decide⟩,⟨10291, by decide⟩,⟨10292, by decide⟩,⟨10293, by decide⟩,⟨10294, by decide⟩]
def part2 : List (Fin 77381) := [⟨10295, by decide⟩,⟨10296, by decide⟩,⟨10297, by decide⟩,⟨10298, by decide⟩,⟨10299, by decide⟩,⟨10300, by decide⟩,⟨10301, by decide⟩,⟨10302, by decide⟩,⟨10303, by decide⟩,⟨10304, by decide⟩,⟨10305, by decide⟩,⟨10306, by decide⟩,⟨10307, by decide⟩,⟨10308, by decide⟩,⟨10309, by decide⟩,⟨10310, by decide⟩]
def part3 : List (Fin 77381) := [⟨10311, by decide⟩,⟨10312, by decide⟩,⟨10313, by decide⟩,⟨10314, by decide⟩,⟨10315, by decide⟩,⟨10316, by decide⟩,⟨10317, by decide⟩,⟨10318, by decide⟩,⟨10319, by decide⟩,⟨10320, by decide⟩,⟨10321, by decide⟩,⟨10322, by decide⟩,⟨10323, by decide⟩,⟨10324, by decide⟩,⟨10325, by decide⟩,⟨10326, by decide⟩]
def part4 : List (Fin 77381) := [⟨10327, by decide⟩,⟨10328, by decide⟩,⟨10329, by decide⟩,⟨10330, by decide⟩,⟨10331, by decide⟩,⟨10332, by decide⟩,⟨10333, by decide⟩,⟨10334, by decide⟩,⟨10335, by decide⟩,⟨10336, by decide⟩,⟨10337, by decide⟩,⟨10338, by decide⟩,⟨10339, by decide⟩,⟨10340, by decide⟩,⟨10341, by decide⟩,⟨10342, by decide⟩]
def part5 : List (Fin 77381) := [⟨10343, by decide⟩,⟨10344, by decide⟩,⟨10345, by decide⟩,⟨10346, by decide⟩,⟨10347, by decide⟩,⟨10348, by decide⟩,⟨10349, by decide⟩,⟨10350, by decide⟩,⟨10351, by decide⟩,⟨10352, by decide⟩,⟨10353, by decide⟩,⟨10354, by decide⟩,⟨10355, by decide⟩,⟨10356, by decide⟩,⟨10357, by decide⟩,⟨10358, by decide⟩]
def part6 : List (Fin 77381) := [⟨10359, by decide⟩,⟨10360, by decide⟩,⟨10361, by decide⟩,⟨10362, by decide⟩,⟨10363, by decide⟩,⟨10364, by decide⟩,⟨10365, by decide⟩,⟨10366, by decide⟩,⟨10367, by decide⟩,⟨10368, by decide⟩,⟨10369, by decide⟩,⟨10370, by decide⟩,⟨10371, by decide⟩,⟨10372, by decide⟩,⟨10373, by decide⟩,⟨10374, by decide⟩]
def part7 : List (Fin 77381) := [⟨10375, by decide⟩,⟨10376, by decide⟩,⟨10377, by decide⟩,⟨10378, by decide⟩,⟨10379, by decide⟩,⟨10380, by decide⟩,⟨10381, by decide⟩,⟨10382, by decide⟩,⟨10383, by decide⟩,⟨10384, by decide⟩,⟨10385, by decide⟩,⟨10386, by decide⟩,⟨10387, by decide⟩,⟨10388, by decide⟩,⟨10389, by decide⟩,⟨10390, by decide⟩]
def allParts : List (Fin 77381) := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))
theorem parts_exact : allParts = blockIds 10263 128 := by decide +kernel
theorem part0_checked : nodeChecks rows303 tails303 part0 = true := by decide +kernel
theorem part1_checked : nodeChecks rows303 tails303 part1 = true := by decide +kernel
theorem part2_checked : nodeChecks rows303 tails303 part2 = true := by decide +kernel
theorem part3_checked : nodeChecks rows303 tails303 part3 = true := by decide +kernel
theorem part4_checked : nodeChecks rows303 tails303 part4 = true := by decide +kernel
theorem part5_checked : nodeChecks rows303 tails303 part5 = true := by decide +kernel
theorem part6_checked : nodeChecks rows303 tails303 part6 = true := by decide +kernel
theorem part7_checked : nodeChecks rows303 tails303 part7 = true := by decide +kernel
theorem chunk_checked : nodeChecks rows303 tails303 (blockIds 10263 128) = true := by
  rw [← parts_exact]
  exact (nodeChecks_append rows303 tails303 part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))))).mpr ⟨part0_checked, (nodeChecks_append rows303 tails303 part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))))).mpr ⟨part1_checked, (nodeChecks_append rows303 tails303 part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([]))))))).mpr ⟨part2_checked, (nodeChecks_append rows303 tails303 part3 (part4 ++ (part5 ++ (part6 ++ (part7 ++ ([])))))).mpr ⟨part3_checked, (nodeChecks_append rows303 tails303 part4 (part5 ++ (part6 ++ (part7 ++ ([]))))).mpr ⟨part4_checked, (nodeChecks_append rows303 tails303 part5 (part6 ++ (part7 ++ ([])))).mpr ⟨part5_checked, (nodeChecks_append rows303 tails303 part6 (part7 ++ ([]))).mpr ⟨part6_checked, (nodeChecks_append rows303 tails303 part7 ([])).mpr ⟨part7_checked, (by rfl : nodeChecks rows303 tails303 [] = true)⟩⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Tree.Checks.N15_10263
