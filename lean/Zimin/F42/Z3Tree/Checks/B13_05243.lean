import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05243`: parents 5243 … 5370

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5243 5371` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05243
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨8167, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨8168, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8169, by decide⟩),
  (.live ⟨8170, by decide⟩, .live ⟨8171, by decide⟩),
  (.live ⟨8172, by decide⟩, .cut ⟨[true], [false], [true,true,false,false,false,false]⟩ [true,false,true,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,false,false,false]⟩ [false,true,true,false,true,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8173, by decide⟩),
  (.live ⟨8174, by decide⟩, .live ⟨8175, by decide⟩),
  (.live ⟨8176, by decide⟩, .live ⟨8177, by decide⟩),
  (.live ⟨8178, by decide⟩, .live ⟨8179, by decide⟩),
  (.live ⟨8180, by decide⟩, .live ⟨8181, by decide⟩),
  (.live ⟨8182, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,false]⟩ [true,false,true,true,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,false,false]⟩ [false,true,true,false,true,true,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨8183, by decide⟩, .live ⟨8184, by decide⟩),
  (.live ⟨8185, by decide⟩, .live ⟨8186, by decide⟩),
  (.live ⟨8187, by decide⟩, .live ⟨8188, by decide⟩),
  (.live ⟨8189, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false]⟩ [true,false,true,true,true,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,true,true,true,false]⟩ [false,true,true,false,true,true,true,true,true,false,false,true,true,false], .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.live ⟨8190, by decide⟩, .live ⟨8191, by decide⟩),
  (.live ⟨8192, by decide⟩, .live ⟨8193, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8194, by decide⟩),
  (.live ⟨8195, by decide⟩, .live ⟨8196, by decide⟩),
  (.live ⟨8197, by decide⟩, .live ⟨8198, by decide⟩),
  (.live ⟨8199, by decide⟩, .live ⟨8200, by decide⟩),
  (.live ⟨8201, by decide⟩, .live ⟨8202, by decide⟩),
  (.live ⟨8203, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨8204, by decide⟩),
  (.live ⟨8205, by decide⟩, .live ⟨8206, by decide⟩),
  (.live ⟨8207, by decide⟩, .live ⟨8208, by decide⟩),
  (.live ⟨8209, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false,false]⟩ [true,true,true,false,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨8210, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨8211, by decide⟩),
  (.live ⟨8212, by decide⟩, .live ⟨8213, by decide⟩),
  (.live ⟨8214, by decide⟩, .live ⟨8215, by decide⟩),
  (.live ⟨8216, by decide⟩, .live ⟨8217, by decide⟩),
  (.live ⟨8218, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,true,false]⟩ [true,true,true,false,false,false,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨8219, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨8220, by decide⟩),
  (.live ⟨8221, by decide⟩, .live ⟨8222, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨8223, by decide⟩),
  (.live ⟨8224, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨8225, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨8226, by decide⟩),
  (.live ⟨8227, by decide⟩, .live ⟨8228, by decide⟩),
  (.live ⟨8229, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false,false]⟩ [true,true,true,false,false,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨8230, by decide⟩),
  (.live ⟨8231, by decide⟩, .live ⟨8232, by decide⟩),
  (.live ⟨8233, by decide⟩, .live ⟨8234, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8235, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨8236, by decide⟩),
  (.live ⟨8237, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,false,true,true,true]),
  (.live ⟨8238, by decide⟩, .live ⟨8239, by decide⟩),
  (.live ⟨8240, by decide⟩, .live ⟨8241, by decide⟩),
  (.live ⟨8242, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,true,false]⟩ [true,true,true,false,false,true,false,false,true,false,true,true,true]),
  (.live ⟨8243, by decide⟩, .cut ⟨[true], [false,false], [false,false,true]⟩ [true,false,false,true,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨8244, by decide⟩),
  (.live ⟨8245, by decide⟩, .live ⟨8246, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8247, by decide⟩),
  (.live ⟨8248, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨8249, by decide⟩, .live ⟨8250, by decide⟩),
  (.live ⟨8251, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,true,false]⟩ [true,true,true,false,false,true,false,true,true,false,true,true,true]),
  (.live ⟨8252, by decide⟩, .live ⟨8253, by decide⟩),
  (.live ⟨8254, by decide⟩, .live ⟨8255, by decide⟩),
  (.live ⟨8256, by decide⟩, .live ⟨8257, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,false,false]⟩ [true,true,true,false,false,true,true,false,false,false,true,true,true]),
  (.live ⟨8258, by decide⟩, .cut ⟨[true], [false,false], [true,false,false]⟩ [true,false,false,true,true,false,false,true,false,false,true]),
  (.live ⟨8259, by decide⟩, .live ⟨8260, by decide⟩),
  (.live ⟨8261, by decide⟩, .live ⟨8262, by decide⟩),
  (.live ⟨8263, by decide⟩, .live ⟨8264, by decide⟩),
  (.live ⟨8265, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .cut ⟨[true], [true], [false,false,true,true,false,true,false]⟩ [true,true,true,false,false,true,true,false,true,false,true,true,true]),
  (.live ⟨8266, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.live ⟨8267, by decide⟩, .live ⟨8268, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨8269, by decide⟩),
  (.live ⟨8270, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,false,true,true,true]),
  (.live ⟨8271, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨8272, by decide⟩),
  (.live ⟨8273, by decide⟩, .live ⟨8274, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8275, by decide⟩),
  (.live ⟨8276, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,true,false,false]⟩ [true,true,true,false,true,false,false,true,false,false,true,true,true]),
  (.live ⟨8277, by decide⟩, .live ⟨8278, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨8279, by decide⟩),
  (.live ⟨8280, by decide⟩, .live ⟨8281, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8282, by decide⟩),
  (.live ⟨8283, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false,false]⟩ [true,true,true,false,true,false,true,false,false,false,true,true,true]),
  (.live ⟨8284, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨8285, by decide⟩, .live ⟨8286, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨8287, by decide⟩),
  (.live ⟨8288, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,true,false,false]⟩ [true,true,true,false,true,false,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8289, by decide⟩),
  (.live ⟨8290, by decide⟩, .live ⟨8291, by decide⟩),
  (.live ⟨8292, by decide⟩, .cut ⟨[true], [false], [true,false,false,false,false]⟩ [true,false,true,true,false,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8293, by decide⟩),
  (.live ⟨8294, by decide⟩, .live ⟨8295, by decide⟩),
  (.live ⟨8296, by decide⟩, .live ⟨8297, by decide⟩),
  (.live ⟨8298, by decide⟩, .live ⟨8299, by decide⟩),
  (.live ⟨8300, by decide⟩, .live ⟨8301, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8302, by decide⟩),
  (.live ⟨8303, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,true,false,false]⟩ [true,true,true,false,true,true,false,true,false,false,true,true,true]),
  (.live ⟨8304, by decide⟩, .live ⟨8305, by decide⟩),
  (.live ⟨8306, by decide⟩, .live ⟨8307, by decide⟩),
  (.live ⟨8308, by decide⟩, .live ⟨8309, by decide⟩),
  (.live ⟨8310, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8311, by decide⟩),
  (.live ⟨8312, by decide⟩, .live ⟨8313, by decide⟩),
  (.live ⟨8314, by decide⟩, .live ⟨8315, by decide⟩),
  (.live ⟨8316, by decide⟩, .live ⟨8317, by decide⟩),
  (.live ⟨8318, by decide⟩, .live ⟨8319, by decide⟩),
  (.live ⟨8320, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,true,false]⟩ [true,true,true,false,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨8321, by decide⟩),
  (.live ⟨8322, by decide⟩, .live ⟨8323, by decide⟩),
  (.live ⟨8324, by decide⟩, .live ⟨8325, by decide⟩),
  (.live ⟨8326, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false,false]⟩ [true,true,true,false,false,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨8327, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨8328, by decide⟩),
  (.live ⟨8329, by decide⟩, .live ⟨8330, by decide⟩),
  (.live ⟨8331, by decide⟩, .live ⟨8332, by decide⟩),
  (.live ⟨8333, by decide⟩, .live ⟨8334, by decide⟩),
  (.live ⟨8335, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,true,false]⟩ [true,true,true,false,false,false,true,true,false,true,true,true]),
  (.live ⟨8336, by decide⟩, .live ⟨8337, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8338, by decide⟩),
  (.live ⟨8339, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false,false]⟩ [true,true,true,false,false,true,false,false,false,true,true,true]),
  (.live ⟨8340, by decide⟩, .cut ⟨[true], [false,false], [false,false]⟩ [true,false,false,true,false,false,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨8341, by decide⟩),
  (.live ⟨8342, by decide⟩, .live ⟨8343, by decide⟩),
  (.live ⟨8344, by decide⟩, .live ⟨8345, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5243 < data.size then data[k - 5243]'h else (.missing, .missing)
def part0 : List ℕ := [5243, 5244, 5245, 5246, 5247, 5248, 5249, 5250, 5251, 5252, 5253, 5254, 5255, 5256, 5257, 5258]
def part1 : List ℕ := [5259, 5260, 5261, 5262, 5263, 5264, 5265, 5266, 5267, 5268, 5269, 5270, 5271, 5272, 5273, 5274]
def part2 : List ℕ := [5275, 5276, 5277, 5278, 5279, 5280, 5281, 5282, 5283, 5284, 5285, 5286, 5287, 5288, 5289, 5290]
def part3 : List ℕ := [5291, 5292, 5293, 5294, 5295, 5296, 5297, 5298, 5299, 5300, 5301, 5302, 5303, 5304, 5305, 5306]
def part4 : List ℕ := [5307, 5308, 5309, 5310, 5311, 5312, 5313, 5314, 5315, 5316, 5317, 5318, 5319, 5320, 5321, 5322]
def part5 : List ℕ := [5323, 5324, 5325, 5326, 5327, 5328, 5329, 5330, 5331, 5332, 5333, 5334, 5335, 5336, 5337, 5338]
def part6 : List ℕ := [5339, 5340, 5341, 5342, 5343, 5344, 5345, 5346, 5347, 5348, 5349, 5350, 5351, 5352, 5353, 5354]
def part7 : List ℕ := [5355, 5356, 5357, 5358, 5359, 5360, 5361, 5362, 5363, 5364, 5365, 5366, 5367, 5368, 5369, 5370]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5243 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5243 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5243 5371 := isem_of_all desc 10263 5243 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05243
