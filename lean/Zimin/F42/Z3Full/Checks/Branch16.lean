import Zimin.F42.Z3Full.Rows303

/-!
# Z3Full — check module `Branch16`: IDs 10263 … 10390

`chunk_checked`: both branches of every ID by `ShortCircuit.branch` (= `checkBranch`) on the full table and every live
child below 21353 (`brOkKN 21353`), over `List.range' 10263 128`, proved in 8 explicit parts of at most 16 IDs by plain
`decide` (checked by the kernel; no native evaluation) and composed with `all_append_true`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.Checks.Branch16
open Words Z3Core Z3Table Z3Prefix Z3Upto11

def part0 : List ℕ := [10263, 10264, 10265, 10266, 10267, 10268, 10269, 10270, 10271, 10272, 10273, 10274, 10275, 10276, 10277, 10278]
def part1 : List ℕ := [10279, 10280, 10281, 10282, 10283, 10284, 10285, 10286, 10287, 10288, 10289, 10290, 10291, 10292, 10293, 10294]
def part2 : List ℕ := [10295, 10296, 10297, 10298, 10299, 10300, 10301, 10302, 10303, 10304, 10305, 10306, 10307, 10308, 10309, 10310]
def part3 : List ℕ := [10311, 10312, 10313, 10314, 10315, 10316, 10317, 10318, 10319, 10320, 10321, 10322, 10323, 10324, 10325, 10326]
def part4 : List ℕ := [10327, 10328, 10329, 10330, 10331, 10332, 10333, 10334, 10335, 10336, 10337, 10338, 10339, 10340, 10341, 10342]
def part5 : List ℕ := [10343, 10344, 10345, 10346, 10347, 10348, 10349, 10350, 10351, 10352, 10353, 10354, 10355, 10356, 10357, 10358]
def part6 : List ℕ := [10359, 10360, 10361, 10362, 10363, 10364, 10365, 10366, 10367, 10368, 10369, 10370, 10371, 10372, 10373, 10374]
def part7 : List ℕ := [10375, 10376, 10377, 10378, 10379, 10380, 10381, 10382, 10383, 10384, 10385, 10386, 10387, 10388, 10389, 10390]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 10263 128 := by decide
theorem part0_checked : part0.all (brOkKN 21353) = true := by decide
theorem part1_checked : part1.all (brOkKN 21353) = true := by decide
theorem part2_checked : part2.all (brOkKN 21353) = true := by decide
theorem part3_checked : part3.all (brOkKN 21353) = true := by decide
theorem part4_checked : part4.all (brOkKN 21353) = true := by decide
theorem part5_checked : part5.all (brOkKN 21353) = true := by decide
theorem part6_checked : part6.all (brOkKN 21353) = true := by decide
theorem part7_checked : part7.all (brOkKN 21353) = true := by decide
theorem chunk_checked : (List.range' 10263 128).all (brOkKN 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkKN 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkKN 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkKN 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkKN 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkKN 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkKN 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkKN 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
end Zimin.F42.Z3Full.Checks.Branch16
