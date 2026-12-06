import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05371`: parents 5371 … 5498

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5371 5499` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05371
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨8346, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,true,false]⟩ [true,true,true,false,false,true,false,true,false,true,true,true]),
  (.live ⟨8347, by decide⟩, .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨8348, by decide⟩),
  (.live ⟨8349, by decide⟩, .live ⟨8350, by decide⟩),
  (.live ⟨8351, by decide⟩, .live ⟨8352, by decide⟩),
  (.live ⟨8353, by decide⟩, .live ⟨8354, by decide⟩),
  (.live ⟨8355, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false,false]⟩ [true,true,true,false,false,true,true,false,false,true,true,true]),
  (.live ⟨8356, by decide⟩, .cut ⟨[true], [false,false], [true,false]⟩ [true,false,false,true,true,false,true,false,false,true]),
  (.live ⟨8357, by decide⟩, .live ⟨8358, by decide⟩),
  (.live ⟨8359, by decide⟩, .live ⟨8360, by decide⟩),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8361, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨8362, by decide⟩),
  (.live ⟨8363, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false,false]⟩ [true,true,true,false,true,false,false,false,false,true,true,true]),
  (.live ⟨8364, by decide⟩, .cut ⟨[true], [false], [false,false,false,true]⟩ [true,false,true,false,false,false,true,true,false,true]),
  (.live ⟨8365, by decide⟩, .live ⟨8366, by decide⟩),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨8367, by decide⟩),
  (.live ⟨8368, by decide⟩, .live ⟨8369, by decide⟩),
  (.live ⟨8370, by decide⟩, .live ⟨8371, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8372, by decide⟩),
  (.live ⟨8373, by decide⟩, .cut ⟨[true], [true], [false,true,false,true,false,false]⟩ [true,true,true,false,true,false,true,false,false,true,true,true]),
  (.live ⟨8374, by decide⟩, .live ⟨8375, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨8376, by decide⟩),
  (.live ⟨8377, by decide⟩, .live ⟨8378, by decide⟩),
  (.live ⟨8379, by decide⟩, .live ⟨8380, by decide⟩),
  (.live ⟨8381, by decide⟩, .cut ⟨[true], [false], [true,false,false,false]⟩ [true,false,true,true,false,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .cut ⟨[true], [true], [false,true,true,false,false,false]⟩ [true,true,true,false,true,true,false,false,false,true,true,true]),
  (.live ⟨8382, by decide⟩, .live ⟨8383, by decide⟩),
  (.live ⟨8384, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨8385, by decide⟩, .live ⟨8386, by decide⟩),
  (.live ⟨8387, by decide⟩, .live ⟨8388, by decide⟩),
  (.live ⟨8389, by decide⟩, .live ⟨8390, by decide⟩),
  (.live ⟨8391, by decide⟩, .live ⟨8392, by decide⟩),
  (.live ⟨8393, by decide⟩, .live ⟨8394, by decide⟩),
  (.live ⟨8395, by decide⟩, .cut ⟨[true], [true], [false,false,false,false,false]⟩ [true,true,true,false,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8396, by decide⟩),
  (.live ⟨8397, by decide⟩, .live ⟨8398, by decide⟩),
  (.live ⟨8399, by decide⟩, .live ⟨8400, by decide⟩),
  (.live ⟨8401, by decide⟩, .live ⟨8402, by decide⟩),
  (.live ⟨8403, by decide⟩, .live ⟨8404, by decide⟩),
  (.live ⟨8405, by decide⟩, .cut ⟨[true], [true], [false,false,false,true,false]⟩ [true,true,true,false,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .live ⟨8406, by decide⟩),
  (.live ⟨8407, by decide⟩, .live ⟨8408, by decide⟩),
  (.live ⟨8409, by decide⟩, .live ⟨8410, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8411, by decide⟩),
  (.live ⟨8412, by decide⟩, .live ⟨8413, by decide⟩),
  (.live ⟨8414, by decide⟩, .cut ⟨[true], [true], [false,false,true,false,false]⟩ [true,true,true,false,false,true,false,false,true,true,true]),
  (.live ⟨8415, by decide⟩, .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨8416, by decide⟩),
  (.live ⟨8417, by decide⟩, .live ⟨8418, by decide⟩),
  (.live ⟨8419, by decide⟩, .live ⟨8420, by decide⟩),
  (.live ⟨8421, by decide⟩, .live ⟨8422, by decide⟩),
  (.live ⟨8423, by decide⟩, .live ⟨8424, by decide⟩),
  (.live ⟨8425, by decide⟩, .cut ⟨[true], [true], [false,false,true,true,false]⟩ [true,true,true,false,false,true,true,false,true,true,true]),
  (.live ⟨8426, by decide⟩, .live ⟨8427, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8428, by decide⟩),
  (.live ⟨8429, by decide⟩, .cut ⟨[true], [true], [false,true,false,false,false]⟩ [true,true,true,false,true,false,false,false,true,true,true]),
  (.live ⟨8430, by decide⟩, .live ⟨8431, by decide⟩),
  (.live ⟨8432, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨8433, by decide⟩, .live ⟨8434, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨8435, by decide⟩),
  (.live ⟨8436, by decide⟩, .live ⟨8437, by decide⟩),
  (.live ⟨8438, by decide⟩, .live ⟨8439, by decide⟩),
  (.live ⟨8440, by decide⟩, .live ⟨8441, by decide⟩),
  (.live ⟨8442, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.live ⟨8443, by decide⟩, .cut ⟨[true], [true], [false,true,true,false,false]⟩ [true,true,true,false,true,true,false,false,true,true,true]),
  (.live ⟨8444, by decide⟩, .live ⟨8445, by decide⟩),
  (.live ⟨8446, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8447, by decide⟩),
  (.live ⟨8448, by decide⟩, .live ⟨8449, by decide⟩),
  (.live ⟨8450, by decide⟩, .live ⟨8451, by decide⟩),
  (.live ⟨8452, by decide⟩, .cut ⟨[true], [true], [false,false,false,false]⟩ [true,true,true,false,false,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .live ⟨8453, by decide⟩),
  (.live ⟨8454, by decide⟩, .live ⟨8455, by decide⟩),
  (.live ⟨8456, by decide⟩, .live ⟨8457, by decide⟩),
  (.live ⟨8458, by decide⟩, .live ⟨8459, by decide⟩),
  (.live ⟨8460, by decide⟩, .live ⟨8461, by decide⟩),
  (.live ⟨8462, by decide⟩, .live ⟨8463, by decide⟩),
  (.live ⟨8464, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.live ⟨8465, by decide⟩, .live ⟨8466, by decide⟩),
  (.live ⟨8467, by decide⟩, .live ⟨8468, by decide⟩),
  (.live ⟨8469, by decide⟩, .live ⟨8470, by decide⟩),
  (.cut ⟨[false], [true], [false]⟩ [false,true,false,false,false,true,false], .live ⟨8471, by decide⟩),
  (.live ⟨8472, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨8473, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.live ⟨8474, by decide⟩, .live ⟨8475, by decide⟩),
  (.live ⟨8476, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨8477, by decide⟩, .live ⟨8478, by decide⟩),
  (.live ⟨8479, by decide⟩, .live ⟨8480, by decide⟩),
  (.live ⟨8481, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨8482, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true]⟩ [false,false,false,true,false,false,true,false,false,false], .live ⟨8483, by decide⟩),
  (.cut ⟨[false], [true], [false,true]⟩ [false,true,false,false,true,false,true,false], .live ⟨8484, by decide⟩),
  (.live ⟨8485, by decide⟩, .live ⟨8486, by decide⟩),
  (.live ⟨8487, by decide⟩, .live ⟨8488, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨8489, by decide⟩),
  (.live ⟨8490, by decide⟩, .live ⟨8491, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true]⟩ [false,false,false,true,false,true,true,false,false,false], .live ⟨8492, by decide⟩),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨8493, by decide⟩),
  (.live ⟨8494, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8495, by decide⟩, .live ⟨8496, by decide⟩),
  (.live ⟨8497, by decide⟩, .live ⟨8498, by decide⟩),
  (.live ⟨8499, by decide⟩, .live ⟨8500, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true]⟩ [false,false,false,true,true,false,true,false,false,false], .live ⟨8501, by decide⟩),
  (.live ⟨8502, by decide⟩, .live ⟨8503, by decide⟩),
  (.live ⟨8504, by decide⟩, .live ⟨8505, by decide⟩),
  (.live ⟨8506, by decide⟩, .live ⟨8507, by decide⟩),
  (.live ⟨8508, by decide⟩, .live ⟨8509, by decide⟩),
  (.live ⟨8510, by decide⟩, .live ⟨8511, by decide⟩),
  (.live ⟨8512, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .live ⟨8513, by decide⟩),
  (.live ⟨8514, by decide⟩, .live ⟨8515, by decide⟩),
  (.live ⟨8516, by decide⟩, .live ⟨8517, by decide⟩),
  (.live ⟨8518, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨8519, by decide⟩),
  (.live ⟨8520, by decide⟩, .live ⟨8521, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨8522, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨8523, by decide⟩),
  (.live ⟨8524, by decide⟩, .live ⟨8525, by decide⟩),
  (.live ⟨8526, by decide⟩, .live ⟨8527, by decide⟩),
  (.live ⟨8528, by decide⟩, .live ⟨8529, by decide⟩),
  (.live ⟨8530, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨8531, by decide⟩, .live ⟨8532, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨8533, by decide⟩),
  (.live ⟨8534, by decide⟩, .live ⟨8535, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨8536, by decide⟩),
  (.live ⟨8537, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8538, by decide⟩, .live ⟨8539, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨8540, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5371 < data.size then data[k - 5371]'h else (.missing, .missing)
def part0 : List ℕ := [5371, 5372, 5373, 5374, 5375, 5376, 5377, 5378, 5379, 5380, 5381, 5382, 5383, 5384, 5385, 5386]
def part1 : List ℕ := [5387, 5388, 5389, 5390, 5391, 5392, 5393, 5394, 5395, 5396, 5397, 5398, 5399, 5400, 5401, 5402]
def part2 : List ℕ := [5403, 5404, 5405, 5406, 5407, 5408, 5409, 5410, 5411, 5412, 5413, 5414, 5415, 5416, 5417, 5418]
def part3 : List ℕ := [5419, 5420, 5421, 5422, 5423, 5424, 5425, 5426, 5427, 5428, 5429, 5430, 5431, 5432, 5433, 5434]
def part4 : List ℕ := [5435, 5436, 5437, 5438, 5439, 5440, 5441, 5442, 5443, 5444, 5445, 5446, 5447, 5448, 5449, 5450]
def part5 : List ℕ := [5451, 5452, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466]
def part6 : List ℕ := [5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482]
def part7 : List ℕ := [5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5371 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5371 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5371 5499 := isem_of_all desc 10263 5371 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05371
