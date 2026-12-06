import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_08879`: parents 8879 … 9006

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 8879 9007` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_08879
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨13230, by decide⟩),
  (.live ⟨13231, by decide⟩, .live ⟨13232, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,false,true,true,true,false,false,true]),
  (.live ⟨13233, by decide⟩, .live ⟨13234, by decide⟩),
  (.live ⟨13235, by decide⟩, .live ⟨13236, by decide⟩),
  (.live ⟨13237, by decide⟩, .live ⟨13238, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,false,true]⟩ [false,true,true,false,false,false,true,false,true,false,true,true,false], .live ⟨13239, by decide⟩),
  (.live ⟨13240, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13241, by decide⟩, .live ⟨13242, by decide⟩),
  (.live ⟨13243, by decide⟩, .live ⟨13244, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,true,true,true]⟩ [false,true,true,false,false,false,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,true,false,false,true]),
  (.live ⟨13245, by decide⟩, .live ⟨13246, by decide⟩),
  (.live ⟨13247, by decide⟩, .live ⟨13248, by decide⟩),
  (.live ⟨13249, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13250, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨13251, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false,false]⟩ [false,true,true,false,false,true,false,false,false,false,true,true,false], .live ⟨13252, by decide⟩),
  (.live ⟨13253, by decide⟩, .live ⟨13254, by decide⟩),
  (.live ⟨13255, by decide⟩, .live ⟨13256, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13257, by decide⟩),
  (.live ⟨13258, by decide⟩, .live ⟨13259, by decide⟩),
  (.live ⟨13260, by decide⟩, .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨13261, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨13262, by decide⟩, .live ⟨13263, by decide⟩),
  (.live ⟨13264, by decide⟩, .live ⟨13265, by decide⟩),
  (.live ⟨13266, by decide⟩, .live ⟨13267, by decide⟩),
  (.live ⟨13268, by decide⟩, .live ⟨13269, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨13270, by decide⟩),
  (.live ⟨13271, by decide⟩, .live ⟨13272, by decide⟩),
  (.live ⟨13273, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨13274, by decide⟩),
  (.live ⟨13275, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨13276, by decide⟩, .live ⟨13277, by decide⟩),
  (.live ⟨13278, by decide⟩, .live ⟨13279, by decide⟩),
  (.live ⟨13280, by decide⟩, .live ⟨13281, by decide⟩),
  (.live ⟨13282, by decide⟩, .cut ⟨[true], [false,false], [true,true,false]⟩ [true,false,false,true,true,true,false,true,false,false,true]),
  (.live ⟨13283, by decide⟩, .live ⟨13284, by decide⟩),
  (.live ⟨13285, by decide⟩, .live ⟨13286, by decide⟩),
  (.live ⟨13287, by decide⟩, .live ⟨13288, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true,true,true]⟩ [false,true,true,false,false,true,true,true,true,false,true,true,false], .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨13289, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.live ⟨13290, by decide⟩, .live ⟨13291, by decide⟩),
  (.live ⟨13292, by decide⟩, .live ⟨13293, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨13294, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,false,false,false]⟩ [false,true,true,false,true,false,false,false,false,false,true,true,false], .live ⟨13295, by decide⟩),
  (.live ⟨13296, by decide⟩, .live ⟨13297, by decide⟩),
  (.live ⟨13298, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨13299, by decide⟩, .live ⟨13300, by decide⟩),
  (.live ⟨13301, by decide⟩, .live ⟨13302, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨13303, by decide⟩),
  (.cut ⟨[false], [true,true], [true,false,true,false,false]⟩ [false,true,true,false,true,false,true,false,false,false,true,true,false], .live ⟨13304, by decide⟩),
  (.live ⟨13305, by decide⟩, .live ⟨13306, by decide⟩),
  (.live ⟨13307, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,false,true,true,true]⟩ [true,false,false,true,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨13308, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨13309, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13310, by decide⟩),
  (.live ⟨13311, by decide⟩, .live ⟨13312, by decide⟩),
  (.live ⟨13313, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨13314, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,true,true,false,false,false]⟩ [true,false,false,true,true,false,true,true,false,false,false,true,false,false,true]),
  (.live ⟨13315, by decide⟩, .live ⟨13316, by decide⟩),
  (.live ⟨13317, by decide⟩, .live ⟨13318, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13319, by decide⟩),
  (.live ⟨13320, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,false,true,true]⟩ [true,false,false,true,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨13321, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨13322, by decide⟩, .live ⟨13323, by decide⟩),
  (.live ⟨13324, by decide⟩, .live ⟨13325, by decide⟩),
  (.live ⟨13326, by decide⟩, .live ⟨13327, by decide⟩),
  (.live ⟨13328, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false]⟩ [true,false,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨13329, by decide⟩, .live ⟨13330, by decide⟩),
  (.live ⟨13331, by decide⟩, .live ⟨13332, by decide⟩),
  (.live ⟨13333, by decide⟩, .live ⟨13334, by decide⟩),
  (.live ⟨13335, by decide⟩, .cut ⟨[true], [false,false], [true,false,true,true,true,true,true]⟩ [true,false,false,true,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨13336, by decide⟩, .live ⟨13337, by decide⟩),
  (.live ⟨13338, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,false]⟩ [true,false,false,true,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨13339, by decide⟩, .live ⟨13340, by decide⟩),
  (.live ⟨13341, by decide⟩, .live ⟨13342, by decide⟩),
  (.live ⟨13343, by decide⟩, .live ⟨13344, by decide⟩),
  (.live ⟨13345, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,false,true]⟩ [true,false,false,true,true,true,false,false,false,false,true,true,false,false,true]),
  (.live ⟨13346, by decide⟩, .live ⟨13347, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,false,false,false,true,false]⟩ [true,false,false,true,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨13348, by decide⟩),
  (.live ⟨13349, by decide⟩, .live ⟨13350, by decide⟩),
  (.live ⟨13351, by decide⟩, .live ⟨13352, by decide⟩),
  (.live ⟨13353, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13354, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨13355, by decide⟩),
  (.live ⟨13356, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨13357, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨13358, by decide⟩, .live ⟨13359, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨13360, by decide⟩),
  (.live ⟨13361, by decide⟩, .live ⟨13362, by decide⟩),
  (.live ⟨13363, by decide⟩, .live ⟨13364, by decide⟩),
  (.live ⟨13365, by decide⟩, .live ⟨13366, by decide⟩),
  (.live ⟨13367, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨13368, by decide⟩, .live ⟨13369, by decide⟩),
  (.live ⟨13370, by decide⟩, .cut ⟨[true], [false,false], [true,true,false,true,true,false,true]⟩ [true,false,false,true,true,true,false,true,true,false,true,true,false,false,true]),
  (.live ⟨13371, by decide⟩, .live ⟨13372, by decide⟩),
  (.live ⟨13373, by decide⟩, .live ⟨13374, by decide⟩),
  (.live ⟨13375, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,false]⟩ [true,false,false,true,true,true,true,false,false,false,false,true,false,false,true]),
  (.live ⟨13376, by decide⟩, .live ⟨13377, by decide⟩),
  (.live ⟨13378, by decide⟩, .live ⟨13379, by decide⟩),
  (.live ⟨13380, by decide⟩, .live ⟨13381, by decide⟩),
  (.live ⟨13382, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,false,false,false,true]⟩ [true,false,false,true,true,true,true,false,false,false,true,true,false,false,true]),
  (.live ⟨13383, by decide⟩, .live ⟨13384, by decide⟩),
  (.live ⟨13385, by decide⟩, .live ⟨13386, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨13387, by decide⟩),
  (.live ⟨13388, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨13389, by decide⟩, .live ⟨13390, by decide⟩),
  (.live ⟨13391, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,false,true]⟩ [true,false,false,true,true,true,true,false,true,false,true,true,false,false,true]),
  (.live ⟨13392, by decide⟩, .live ⟨13393, by decide⟩),
  (.live ⟨13394, by decide⟩, .live ⟨13395, by decide⟩),
  (.live ⟨13396, by decide⟩, .cut ⟨[true], [false,false], [true,true,true,false,true,true,false]⟩ [true,false,false,true,true,true,true,false,true,true,false,true,false,false,true]),
  (.live ⟨13397, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨13398, by decide⟩),
  (.live ⟨13399, by decide⟩, .live ⟨13400, by decide⟩),
  (.live ⟨13401, by decide⟩, .live ⟨13402, by decide⟩),
  (.live ⟨13403, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,true,true,true,false,false,false]⟩ [true,false,false,true,true,true,true,true,false,false,false,true,false,false,true]),
  (.live ⟨13404, by decide⟩, .live ⟨13405, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 8879 < data.size then data[k - 8879]'h else (.missing, .missing)
def part0 : List ℕ := [8879, 8880, 8881, 8882, 8883, 8884, 8885, 8886, 8887, 8888, 8889, 8890, 8891, 8892, 8893, 8894]
def part1 : List ℕ := [8895, 8896, 8897, 8898, 8899, 8900, 8901, 8902, 8903, 8904, 8905, 8906, 8907, 8908, 8909, 8910]
def part2 : List ℕ := [8911, 8912, 8913, 8914, 8915, 8916, 8917, 8918, 8919, 8920, 8921, 8922, 8923, 8924, 8925, 8926]
def part3 : List ℕ := [8927, 8928, 8929, 8930, 8931, 8932, 8933, 8934, 8935, 8936, 8937, 8938, 8939, 8940, 8941, 8942]
def part4 : List ℕ := [8943, 8944, 8945, 8946, 8947, 8948, 8949, 8950, 8951, 8952, 8953, 8954, 8955, 8956, 8957, 8958]
def part5 : List ℕ := [8959, 8960, 8961, 8962, 8963, 8964, 8965, 8966, 8967, 8968, 8969, 8970, 8971, 8972, 8973, 8974]
def part6 : List ℕ := [8975, 8976, 8977, 8978, 8979, 8980, 8981, 8982, 8983, 8984, 8985, 8986, 8987, 8988, 8989, 8990]
def part7 : List ℕ := [8991, 8992, 8993, 8994, 8995, 8996, 8997, 8998, 8999, 9000, 9001, 9002, 9003, 9004, 9005, 9006]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 8879 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 8879 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 8879 9007 := isem_of_all desc 15115 8879 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_08879
