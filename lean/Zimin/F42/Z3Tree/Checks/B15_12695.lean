import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B15_12695`: parents 12695 … 12822

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 21353
(`brOkD desc 21353`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 21353 12695 12823` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B15_12695
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨18243, by decide⟩),
  (.live ⟨18244, by decide⟩, .live ⟨18245, by decide⟩),
  (.live ⟨18246, by decide⟩, .live ⟨18247, by decide⟩),
  (.live ⟨18248, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨18249, by decide⟩, .live ⟨18250, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨18251, by decide⟩),
  (.live ⟨18252, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18253, by decide⟩, .live ⟨18254, by decide⟩),
  (.live ⟨18255, by decide⟩, .live ⟨18256, by decide⟩),
  (.live ⟨18257, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨18258, by decide⟩, .live ⟨18259, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨18260, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨18261, by decide⟩),
  (.live ⟨18262, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨18263, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨18264, by decide⟩, .live ⟨18265, by decide⟩),
  (.live ⟨18266, by decide⟩, .live ⟨18267, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨18268, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨18269, by decide⟩),
  (.live ⟨18270, by decide⟩, .live ⟨18271, by decide⟩),
  (.live ⟨18272, by decide⟩, .live ⟨18273, by decide⟩),
  (.live ⟨18274, by decide⟩, .live ⟨18275, by decide⟩),
  (.live ⟨18276, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨18277, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨18278, by decide⟩),
  (.live ⟨18279, by decide⟩, .live ⟨18280, by decide⟩),
  (.live ⟨18281, by decide⟩, .live ⟨18282, by decide⟩),
  (.live ⟨18283, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨18284, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨18285, by decide⟩),
  (.live ⟨18286, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨18287, by decide⟩, .live ⟨18288, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨18289, by decide⟩),
  (.live ⟨18290, by decide⟩, .live ⟨18291, by decide⟩),
  (.live ⟨18292, by decide⟩, .live ⟨18293, by decide⟩),
  (.live ⟨18294, by decide⟩, .live ⟨18295, by decide⟩),
  (.live ⟨18296, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨18297, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨18298, by decide⟩),
  (.live ⟨18299, by decide⟩, .live ⟨18300, by decide⟩),
  (.live ⟨18301, by decide⟩, .live ⟨18302, by decide⟩),
  (.live ⟨18303, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨18304, by decide⟩),
  (.live ⟨18305, by decide⟩, .live ⟨18306, by decide⟩),
  (.live ⟨18307, by decide⟩, .live ⟨18308, by decide⟩),
  (.live ⟨18309, by decide⟩, .live ⟨18310, by decide⟩),
  (.live ⟨18311, by decide⟩, .live ⟨18312, by decide⟩),
  (.live ⟨18313, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨18314, by decide⟩),
  (.live ⟨18315, by decide⟩, .live ⟨18316, by decide⟩),
  (.live ⟨18317, by decide⟩, .live ⟨18318, by decide⟩),
  (.live ⟨18319, by decide⟩, .live ⟨18320, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨18321, by decide⟩),
  (.live ⟨18322, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18323, by decide⟩, .live ⟨18324, by decide⟩),
  (.live ⟨18325, by decide⟩, .live ⟨18326, by decide⟩),
  (.live ⟨18327, by decide⟩, .live ⟨18328, by decide⟩),
  (.live ⟨18329, by decide⟩, .live ⟨18330, by decide⟩),
  (.live ⟨18331, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨18332, by decide⟩),
  (.live ⟨18333, by decide⟩, .live ⟨18334, by decide⟩),
  (.live ⟨18335, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨18336, by decide⟩),
  (.live ⟨18337, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨18338, by decide⟩, .live ⟨18339, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨18340, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨18341, by decide⟩),
  (.live ⟨18342, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨18343, by decide⟩, .live ⟨18344, by decide⟩),
  (.live ⟨18345, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨18346, by decide⟩, .live ⟨18347, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨18348, by decide⟩),
  (.live ⟨18349, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18350, by decide⟩, .live ⟨18351, by decide⟩),
  (.live ⟨18352, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨18353, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨18354, by decide⟩),
  (.live ⟨18355, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨18356, by decide⟩, .live ⟨18357, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨18358, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨18359, by decide⟩),
  (.live ⟨18360, by decide⟩, .live ⟨18361, by decide⟩),
  (.live ⟨18362, by decide⟩, .live ⟨18363, by decide⟩),
  (.live ⟨18364, by decide⟩, .live ⟨18365, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨18366, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨18367, by decide⟩, .live ⟨18368, by decide⟩),
  (.live ⟨18369, by decide⟩, .live ⟨18370, by decide⟩),
  (.live ⟨18371, by decide⟩, .live ⟨18372, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨18373, by decide⟩),
  (.live ⟨18374, by decide⟩, .live ⟨18375, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨18376, by decide⟩),
  (.live ⟨18377, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨18378, by decide⟩, .live ⟨18379, by decide⟩),
  (.live ⟨18380, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨18381, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨18382, by decide⟩),
  (.live ⟨18383, by decide⟩, .live ⟨18384, by decide⟩),
  (.live ⟨18385, by decide⟩, .live ⟨18386, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨18387, by decide⟩),
  (.live ⟨18388, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨18389, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨18390, by decide⟩, .live ⟨18391, by decide⟩),
  (.live ⟨18392, by decide⟩, .live ⟨18393, by decide⟩),
  (.live ⟨18394, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨18395, by decide⟩),
  (.live ⟨18396, by decide⟩, .live ⟨18397, by decide⟩),
  (.live ⟨18398, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨18399, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .live ⟨18400, by decide⟩),
  (.live ⟨18401, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨18402, by decide⟩, .live ⟨18403, by decide⟩),
  (.live ⟨18404, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨18405, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨18406, by decide⟩),
  (.live ⟨18407, by decide⟩, .live ⟨18408, by decide⟩),
  (.live ⟨18409, by decide⟩, .live ⟨18410, by decide⟩),
  (.live ⟨18411, by decide⟩, .live ⟨18412, by decide⟩),
  (.live ⟨18413, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨18414, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨18415, by decide⟩),
  (.live ⟨18416, by decide⟩, .live ⟨18417, by decide⟩),
  (.live ⟨18418, by decide⟩, .live ⟨18419, by decide⟩),
  (.live ⟨18420, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .live ⟨18421, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  data.getD (k - 12695) (.missing, .missing)
def part0 : List ℕ := [12695, 12696, 12697, 12698, 12699, 12700, 12701, 12702, 12703, 12704, 12705, 12706, 12707, 12708, 12709, 12710]
def part1 : List ℕ := [12711, 12712, 12713, 12714, 12715, 12716, 12717, 12718, 12719, 12720, 12721, 12722, 12723, 12724, 12725, 12726]
def part2 : List ℕ := [12727, 12728, 12729, 12730, 12731, 12732, 12733, 12734, 12735, 12736, 12737, 12738, 12739, 12740, 12741, 12742]
def part3 : List ℕ := [12743, 12744, 12745, 12746, 12747, 12748, 12749, 12750, 12751, 12752, 12753, 12754, 12755, 12756, 12757, 12758]
def part4 : List ℕ := [12759, 12760, 12761, 12762, 12763, 12764, 12765, 12766, 12767, 12768, 12769, 12770, 12771, 12772, 12773, 12774]
def part5 : List ℕ := [12775, 12776, 12777, 12778, 12779, 12780, 12781, 12782, 12783, 12784, 12785, 12786, 12787, 12788, 12789, 12790]
def part6 : List ℕ := [12791, 12792, 12793, 12794, 12795, 12796, 12797, 12798, 12799, 12800, 12801, 12802, 12803, 12804, 12805, 12806]
def part7 : List ℕ := [12807, 12808, 12809, 12810, 12811, 12812, 12813, 12814, 12815, 12816, 12817, 12818, 12819, 12820, 12821, 12822]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 12695 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 21353) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 21353) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 21353) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 21353) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 21353) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 21353) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 21353) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 21353) = true := by decide +kernel
theorem chunk_checked : (List.range' 12695 128).all (brOkD desc 21353) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 21353) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 21353) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 21353) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 21353) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 21353) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 21353) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 21353) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 21353 12695 12823 := isem_of_all desc 21353 12695 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B15_12695
