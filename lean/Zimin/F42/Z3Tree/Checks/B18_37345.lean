import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B18_37345`: parents 37345 … 37410

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 46291
(`brOkD desc 46291`), in 5 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 46291 37345 37411` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B18_37345
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨46218, by decide⟩, .live ⟨46219, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨46220, by decide⟩, .live ⟨46221, by decide⟩),
  (.live ⟨46222, by decide⟩, .live ⟨46223, by decide⟩),
  (.live ⟨46224, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨46225, by decide⟩, .live ⟨46226, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46227, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨46228, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨46229, by decide⟩, .live ⟨46230, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨46231, by decide⟩),
  (.live ⟨46232, by decide⟩, .live ⟨46233, by decide⟩),
  (.live ⟨46234, by decide⟩, .live ⟨46235, by decide⟩),
  (.live ⟨46236, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨46237, by decide⟩, .live ⟨46238, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨46239, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false,true,true,false]⟩ [false,true,false,false,false,false,false,true,true,false,false,true,false], .live ⟨46240, by decide⟩),
  (.live ⟨46241, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true]),
  (.live ⟨46242, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,false,true,true,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨46243, by decide⟩),
  (.live ⟨46244, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨46245, by decide⟩, .cut ⟨[true], [false], [false,false,true,false,false,false,false,true]⟩ [true,false,true,false,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true]⟩ [true,false,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨46246, by decide⟩, .live ⟨46247, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46248, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,false,true,false], .live ⟨46249, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,true,true,false,false,false,false,true,true,true]),
  (.live ⟨46250, by decide⟩, .cut ⟨[true], [false,false], [true,false,false,true]⟩ [true,false,false,true,true,false,false,true,true,false,false,true]),
  (.live ⟨46251, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,false,false,false,true,true,true]),
  (.live ⟨46252, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,false,true]⟩ [true,false,true,false,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨46253, by decide⟩),
  (.cut ⟨[false], [true], [false,false,true,true,false]⟩ [false,true,false,false,false,true,true,false,false,true,false], .live ⟨46254, by decide⟩),
  (.live ⟨46255, by decide⟩, .live ⟨46256, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false]⟩ [false,true,false,false,true,true,false,false,false,true,false], .live ⟨46257, by decide⟩),
  (.live ⟨46258, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,false,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,false,true,false], .live ⟨46259, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false]⟩ [false,true,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,false,true,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,false,false,false,true,true,true]),
  (.live ⟨46260, by decide⟩, .live ⟨46261, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,true,true,false]⟩ [false,true,false,true,true,false,false,true,true,false,false,true,false], .live ⟨46262, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨46263, by decide⟩),
  (.live ⟨46264, by decide⟩, .live ⟨46265, by decide⟩),
  (.live ⟨46266, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false,true,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false,false,true,false]⟩ [false,true,true,false,false,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨46267, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46268, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨46269, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨46270, by decide⟩, .live ⟨46271, by decide⟩),
  (.live ⟨46272, by decide⟩, .live ⟨46273, by decide⟩),
  (.live ⟨46274, by decide⟩, .live ⟨46275, by decide⟩),
  (.live ⟨46276, by decide⟩, .cut ⟨[true], [false], [true,false,false,true,true,false,false,false]⟩ [true,false,true,true,false,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨46277, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨46278, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨46279, by decide⟩, .live ⟨46280, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨46281, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,true,false]⟩ [false,true,true,false,true,false,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨46282, by decide⟩),
  (.live ⟨46283, by decide⟩, .live ⟨46284, by decide⟩),
  (.live ⟨46285, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨46286, by decide⟩),
  (.live ⟨46287, by decide⟩, .live ⟨46288, by decide⟩),
  (.live ⟨46289, by decide⟩, .live ⟨46290, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 37345) (.missing, .missing)
def part0 : List ℕ := [37345, 37346, 37347, 37348, 37349, 37350, 37351, 37352, 37353, 37354, 37355, 37356, 37357, 37358, 37359, 37360]
def part1 : List ℕ := [37361, 37362, 37363, 37364, 37365, 37366, 37367, 37368, 37369, 37370, 37371, 37372, 37373, 37374, 37375, 37376]
def part2 : List ℕ := [37377, 37378, 37379, 37380, 37381, 37382, 37383, 37384, 37385, 37386, 37387, 37388, 37389, 37390, 37391, 37392]
def part3 : List ℕ := [37393, 37394, 37395, 37396, 37397, 37398, 37399, 37400, 37401, 37402, 37403, 37404, 37405, 37406, 37407, 37408]
def part4 : List ℕ := [37409, 37410]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4))))
theorem parts_exact : allParts = List.range' 37345 66 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 46291) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 46291) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 46291) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 46291) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 46291) = true := by decide +kernel
theorem chunk_checked : (List.range' 37345 66).all (brOkD desc 46291) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 46291) part0 (part1 ++ (part2 ++ (part3 ++ (part4))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 46291) part1 (part2 ++ (part3 ++ (part4)))).mpr ⟨part1_checked, (all_append_true (brOkD desc 46291) part2 (part3 ++ (part4))).mpr ⟨part2_checked, (all_append_true (brOkD desc 46291) part3 (part4)).mpr ⟨part3_checked, part4_checked⟩⟩⟩⟩
theorem chunk_sem : ISem 46291 37345 37411 := isem_of_all desc 46291 37345 66 chunk_checked
end Zimin.F42.Z3Tree.Checks.B18_37345
