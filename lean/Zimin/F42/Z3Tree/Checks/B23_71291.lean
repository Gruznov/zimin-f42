import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B23_71291`: parents 71291 … 71354

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 75037
(`brOkD desc 75037`), in 8 explicit parts of at most 8 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 75037 71291 71355` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B23_71291
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true,true], [true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74349, by decide⟩, .live ⟨74350, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true,true,true,true,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,true,true,true,true,false,false,true,false,false,false], .live ⟨74351, by decide⟩),
  (.live ⟨74352, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨74353, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,true,false,false,true,false]⟩ [false,true,true,false,true,true,true,true,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74354, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨74355, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨74356, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨74357, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74358, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,false,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨74359, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true,true,false,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨74360, by decide⟩, .live ⟨74361, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨74362, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨74363, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true,false,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74364, by decide⟩, .live ⟨74365, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨74366, by decide⟩),
  (.live ⟨74367, by decide⟩, .live ⟨74368, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,false,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,false,true,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,true,false,true]⟩ [true,false,false,true,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨74369, by decide⟩),
  (.live ⟨74370, by decide⟩, .live ⟨74371, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,false,true,true,false,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false]⟩ [true,false,false,true,true,false,true,true,false,true,false,false,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.live ⟨74372, by decide⟩, .cut ⟨[true], [false], [false,false,true,true,false,false,true]⟩ [true,false,true,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨74373, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false], .live ⟨74374, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,false,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false], .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.live ⟨74375, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,true,false]⟩ [false,true,true,false,false,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨74376, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true,true,false,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,true,false,true,true,false,false,true,false,false,false], .live ⟨74377, by decide⟩),
  (.live ⟨74378, by decide⟩, .live ⟨74379, by decide⟩),
  (.live ⟨74380, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,true,false]⟩ [true,true,true,false,false,true,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,false,true,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,true]⟩ [true,false,false,true,false,true,false,true,true,false,false,true]),
  (.live ⟨74381, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨74382, by decide⟩, .live ⟨74383, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨74384, by decide⟩, .live ⟨74385, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,false,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,false]⟩ [true,false,false,true,true,false,true,false,true,false,false,true]),
  (.live ⟨74386, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,true,true,true]),
  (.live ⟨74387, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,true]⟩ [true,false,true,false,false,true,false,false,true,true,false,true]),
  (.live ⟨74388, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true,false,true,false,true,false,false,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,true,false,true,false,false,true,true,false,false,false], .live ⟨74389, by decide⟩),
  (.live ⟨74390, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨74391, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,false,false]⟩ [true,false,true,true,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨74392, by decide⟩, .live ⟨74393, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 71291) (.missing, .missing)
def part0 : List ℕ := [71291, 71292, 71293, 71294, 71295, 71296, 71297, 71298]
def part1 : List ℕ := [71299, 71300, 71301, 71302, 71303, 71304, 71305, 71306]
def part2 : List ℕ := [71307, 71308, 71309, 71310, 71311, 71312, 71313, 71314]
def part3 : List ℕ := [71315, 71316, 71317, 71318, 71319, 71320, 71321, 71322]
def part4 : List ℕ := [71323, 71324, 71325, 71326, 71327, 71328, 71329, 71330]
def part5 : List ℕ := [71331, 71332, 71333, 71334, 71335, 71336, 71337, 71338]
def part6 : List ℕ := [71339, 71340, 71341, 71342, 71343, 71344, 71345, 71346]
def part7 : List ℕ := [71347, 71348, 71349, 71350, 71351, 71352, 71353, 71354]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 71291 64 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 75037) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 75037) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 75037) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 75037) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 75037) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 75037) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 75037) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 75037) = true := by decide +kernel
theorem chunk_checked : (List.range' 71291 64).all (brOkD desc 75037) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 75037) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 75037) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 75037) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 75037) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 75037) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 75037) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 75037) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 75037 71291 71355 := isem_of_all desc 75037 71291 64 chunk_checked
end Zimin.F42.Z3Tree.Checks.B23_71291
