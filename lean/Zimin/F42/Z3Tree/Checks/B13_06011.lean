import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_06011`: parents 6011 … 6138

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 6011 6139` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_06011
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨9268, by decide⟩, .cut ⟨[true], [false], [true,true,true,false,false,true,false,false]⟩ [true,false,true,true,true,true,false,false,true,false,false,true,false,true]),
  (.live ⟨9269, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨9270, by decide⟩, .live ⟨9271, by decide⟩),
  (.live ⟨9272, by decide⟩, .live ⟨9273, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨9274, by decide⟩),
  (.live ⟨9275, by decide⟩, .live ⟨9276, by decide⟩),
  (.live ⟨9277, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,false]⟩ [true,false,true,true,true,true,true,false,false,false,false,true,false,true]),
  (.live ⟨9278, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨9279, by decide⟩),
  (.live ⟨9280, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,false,false,false,true]⟩ [true,false,true,true,true,true,true,false,false,false,true,true,false,true]),
  (.live ⟨9281, by decide⟩, .live ⟨9282, by decide⟩),
  (.live ⟨9283, by decide⟩, .live ⟨9284, by decide⟩),
  (.live ⟨9285, by decide⟩, .live ⟨9286, by decide⟩),
  (.live ⟨9287, by decide⟩, .live ⟨9288, by decide⟩),
  (.live ⟨9289, by decide⟩, .live ⟨9290, by decide⟩),
  (.live ⟨9291, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,false]⟩ [true,false,true,true,true,true,true,true,false,false,false,true,false,true]),
  (.live ⟨9292, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨9293, by decide⟩, .live ⟨9294, by decide⟩),
  (.live ⟨9295, by decide⟩, .cut ⟨[true], [false], [true,true,true,true,true,false,false,true]⟩ [true,false,true,true,true,true,true,true,false,false,true,true,false,true]),
  (.live ⟨9296, by decide⟩, .live ⟨9297, by decide⟩),
  (.live ⟨9298, by decide⟩, .live ⟨9299, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .live ⟨9300, by decide⟩),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨9301, by decide⟩),
  (.live ⟨9302, by decide⟩, .live ⟨9303, by decide⟩),
  (.live ⟨9304, by decide⟩, .live ⟨9305, by decide⟩),
  (.live ⟨9306, by decide⟩, .live ⟨9307, by decide⟩),
  (.live ⟨9308, by decide⟩, .live ⟨9309, by decide⟩),
  (.live ⟨9310, by decide⟩, .live ⟨9311, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .live ⟨9312, by decide⟩),
  (.live ⟨9313, by decide⟩, .live ⟨9314, by decide⟩),
  (.live ⟨9315, by decide⟩, .live ⟨9316, by decide⟩),
  (.live ⟨9317, by decide⟩, .live ⟨9318, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨9319, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨9320, by decide⟩),
  (.live ⟨9321, by decide⟩, .live ⟨9322, by decide⟩),
  (.live ⟨9323, by decide⟩, .live ⟨9324, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨9325, by decide⟩),
  (.live ⟨9326, by decide⟩, .live ⟨9327, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨9328, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨9329, by decide⟩),
  (.live ⟨9330, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨9331, by decide⟩, .live ⟨9332, by decide⟩),
  (.live ⟨9333, by decide⟩, .live ⟨9334, by decide⟩),
  (.live ⟨9335, by decide⟩, .live ⟨9336, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨9337, by decide⟩),
  (.live ⟨9338, by decide⟩, .live ⟨9339, by decide⟩),
  (.live ⟨9340, by decide⟩, .live ⟨9341, by decide⟩),
  (.live ⟨9342, by decide⟩, .live ⟨9343, by decide⟩),
  (.live ⟨9344, by decide⟩, .live ⟨9345, by decide⟩),
  (.live ⟨9346, by decide⟩, .live ⟨9347, by decide⟩),
  (.live ⟨9348, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨9349, by decide⟩),
  (.live ⟨9350, by decide⟩, .live ⟨9351, by decide⟩),
  (.live ⟨9352, by decide⟩, .live ⟨9353, by decide⟩),
  (.live ⟨9354, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨9355, by decide⟩),
  (.live ⟨9356, by decide⟩, .live ⟨9357, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨9358, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨9359, by decide⟩),
  (.live ⟨9360, by decide⟩, .live ⟨9361, by decide⟩),
  (.live ⟨9362, by decide⟩, .live ⟨9363, by decide⟩),
  (.live ⟨9364, by decide⟩, .live ⟨9365, by decide⟩),
  (.live ⟨9366, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨9367, by decide⟩, .live ⟨9368, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨9369, by decide⟩),
  (.live ⟨9370, by decide⟩, .live ⟨9371, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨9372, by decide⟩),
  (.live ⟨9373, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨9374, by decide⟩, .live ⟨9375, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨9376, by decide⟩),
  (.live ⟨9377, by decide⟩, .live ⟨9378, by decide⟩),
  (.live ⟨9379, by decide⟩, .live ⟨9380, by decide⟩),
  (.live ⟨9381, by decide⟩, .live ⟨9382, by decide⟩),
  (.live ⟨9383, by decide⟩, .live ⟨9384, by decide⟩),
  (.live ⟨9385, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨9386, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨9387, by decide⟩),
  (.live ⟨9388, by decide⟩, .live ⟨9389, by decide⟩),
  (.live ⟨9390, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨9391, by decide⟩, .live ⟨9392, by decide⟩),
  (.live ⟨9393, by decide⟩, .live ⟨9394, by decide⟩),
  (.live ⟨9395, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨9396, by decide⟩),
  (.live ⟨9397, by decide⟩, .live ⟨9398, by decide⟩),
  (.live ⟨9399, by decide⟩, .live ⟨9400, by decide⟩),
  (.live ⟨9401, by decide⟩, .live ⟨9402, by decide⟩),
  (.live ⟨9403, by decide⟩, .live ⟨9404, by decide⟩),
  (.live ⟨9405, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨9406, by decide⟩),
  (.live ⟨9407, by decide⟩, .live ⟨9408, by decide⟩),
  (.live ⟨9409, by decide⟩, .live ⟨9410, by decide⟩),
  (.live ⟨9411, by decide⟩, .live ⟨9412, by decide⟩),
  (.live ⟨9413, by decide⟩, .live ⟨9414, by decide⟩),
  (.live ⟨9415, by decide⟩, .live ⟨9416, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨9417, by decide⟩),
  (.live ⟨9418, by decide⟩, .live ⟨9419, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨9420, by decide⟩),
  (.live ⟨9421, by decide⟩, .live ⟨9422, by decide⟩),
  (.live ⟨9423, by decide⟩, .live ⟨9424, by decide⟩),
  (.live ⟨9425, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨9426, by decide⟩, .live ⟨9427, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨9428, by decide⟩),
  (.live ⟨9429, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨9430, by decide⟩, .live ⟨9431, by decide⟩),
  (.live ⟨9432, by decide⟩, .live ⟨9433, by decide⟩),
  (.live ⟨9434, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨9435, by decide⟩, .live ⟨9436, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨9437, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨9438, by decide⟩),
  (.live ⟨9439, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨9440, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨9441, by decide⟩, .live ⟨9442, by decide⟩),
  (.live ⟨9443, by decide⟩, .live ⟨9444, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨9445, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨9446, by decide⟩),
  (.live ⟨9447, by decide⟩, .live ⟨9448, by decide⟩),
  (.live ⟨9449, by decide⟩, .live ⟨9450, by decide⟩),
  (.live ⟨9451, by decide⟩, .live ⟨9452, by decide⟩),
  (.live ⟨9453, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨9454, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨9455, by decide⟩),
  (.live ⟨9456, by decide⟩, .live ⟨9457, by decide⟩),
  (.live ⟨9458, by decide⟩, .live ⟨9459, by decide⟩),
  (.live ⟨9460, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨9461, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨9462, by decide⟩),
  (.live ⟨9463, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 6011 < data.size then data[k - 6011]'h else (.missing, .missing)
def part0 : List ℕ := [6011, 6012, 6013, 6014, 6015, 6016, 6017, 6018, 6019, 6020, 6021, 6022, 6023, 6024, 6025, 6026]
def part1 : List ℕ := [6027, 6028, 6029, 6030, 6031, 6032, 6033, 6034, 6035, 6036, 6037, 6038, 6039, 6040, 6041, 6042]
def part2 : List ℕ := [6043, 6044, 6045, 6046, 6047, 6048, 6049, 6050, 6051, 6052, 6053, 6054, 6055, 6056, 6057, 6058]
def part3 : List ℕ := [6059, 6060, 6061, 6062, 6063, 6064, 6065, 6066, 6067, 6068, 6069, 6070, 6071, 6072, 6073, 6074]
def part4 : List ℕ := [6075, 6076, 6077, 6078, 6079, 6080, 6081, 6082, 6083, 6084, 6085, 6086, 6087, 6088, 6089, 6090]
def part5 : List ℕ := [6091, 6092, 6093, 6094, 6095, 6096, 6097, 6098, 6099, 6100, 6101, 6102, 6103, 6104, 6105, 6106]
def part6 : List ℕ := [6107, 6108, 6109, 6110, 6111, 6112, 6113, 6114, 6115, 6116, 6117, 6118, 6119, 6120, 6121, 6122]
def part7 : List ℕ := [6123, 6124, 6125, 6126, 6127, 6128, 6129, 6130, 6131, 6132, 6133, 6134, 6135, 6136, 6137, 6138]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 6011 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 6011 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 6011 6139 := isem_of_all desc 10263 6011 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_06011
