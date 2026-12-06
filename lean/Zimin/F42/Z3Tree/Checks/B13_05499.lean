import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05499`: parents 5499 … 5626

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5499 5627` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05499
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨8541, by decide⟩, .live ⟨8542, by decide⟩),
  (.live ⟨8543, by decide⟩, .live ⟨8544, by decide⟩),
  (.live ⟨8545, by decide⟩, .live ⟨8546, by decide⟩),
  (.live ⟨8547, by decide⟩, .live ⟨8548, by decide⟩),
  (.live ⟨8549, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨8550, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨8551, by decide⟩),
  (.live ⟨8552, by decide⟩, .live ⟨8553, by decide⟩),
  (.live ⟨8554, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8555, by decide⟩, .live ⟨8556, by decide⟩),
  (.live ⟨8557, by decide⟩, .live ⟨8558, by decide⟩),
  (.live ⟨8559, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨8560, by decide⟩),
  (.live ⟨8561, by decide⟩, .live ⟨8562, by decide⟩),
  (.live ⟨8563, by decide⟩, .live ⟨8564, by decide⟩),
  (.live ⟨8565, by decide⟩, .live ⟨8566, by decide⟩),
  (.live ⟨8567, by decide⟩, .live ⟨8568, by decide⟩),
  (.live ⟨8569, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨8570, by decide⟩),
  (.live ⟨8571, by decide⟩, .live ⟨8572, by decide⟩),
  (.live ⟨8573, by decide⟩, .live ⟨8574, by decide⟩),
  (.live ⟨8575, by decide⟩, .live ⟨8576, by decide⟩),
  (.live ⟨8577, by decide⟩, .live ⟨8578, by decide⟩),
  (.live ⟨8579, by decide⟩, .live ⟨8580, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨8581, by decide⟩),
  (.live ⟨8582, by decide⟩, .live ⟨8583, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨8584, by decide⟩),
  (.live ⟨8585, by decide⟩, .live ⟨8586, by decide⟩),
  (.live ⟨8587, by decide⟩, .live ⟨8588, by decide⟩),
  (.live ⟨8589, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨8590, by decide⟩, .live ⟨8591, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨8592, by decide⟩),
  (.live ⟨8593, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8594, by decide⟩, .live ⟨8595, by decide⟩),
  (.live ⟨8596, by decide⟩, .live ⟨8597, by decide⟩),
  (.live ⟨8598, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨8599, by decide⟩, .live ⟨8600, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨8601, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨8602, by decide⟩),
  (.live ⟨8603, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨8604, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨8605, by decide⟩, .live ⟨8606, by decide⟩),
  (.live ⟨8607, by decide⟩, .live ⟨8608, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨8609, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨8610, by decide⟩),
  (.live ⟨8611, by decide⟩, .live ⟨8612, by decide⟩),
  (.live ⟨8613, by decide⟩, .live ⟨8614, by decide⟩),
  (.live ⟨8615, by decide⟩, .live ⟨8616, by decide⟩),
  (.live ⟨8617, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨8618, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨8619, by decide⟩),
  (.live ⟨8620, by decide⟩, .live ⟨8621, by decide⟩),
  (.live ⟨8622, by decide⟩, .live ⟨8623, by decide⟩),
  (.live ⟨8624, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨8625, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨8626, by decide⟩),
  (.live ⟨8627, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8628, by decide⟩, .live ⟨8629, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨8630, by decide⟩),
  (.live ⟨8631, by decide⟩, .live ⟨8632, by decide⟩),
  (.live ⟨8633, by decide⟩, .live ⟨8634, by decide⟩),
  (.live ⟨8635, by decide⟩, .live ⟨8636, by decide⟩),
  (.live ⟨8637, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨8638, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨8639, by decide⟩),
  (.live ⟨8640, by decide⟩, .live ⟨8641, by decide⟩),
  (.live ⟨8642, by decide⟩, .live ⟨8643, by decide⟩),
  (.live ⟨8644, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨8645, by decide⟩),
  (.live ⟨8646, by decide⟩, .live ⟨8647, by decide⟩),
  (.live ⟨8648, by decide⟩, .live ⟨8649, by decide⟩),
  (.live ⟨8650, by decide⟩, .live ⟨8651, by decide⟩),
  (.live ⟨8652, by decide⟩, .live ⟨8653, by decide⟩),
  (.live ⟨8654, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨8655, by decide⟩),
  (.live ⟨8656, by decide⟩, .live ⟨8657, by decide⟩),
  (.live ⟨8658, by decide⟩, .live ⟨8659, by decide⟩),
  (.live ⟨8660, by decide⟩, .live ⟨8661, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨8662, by decide⟩),
  (.live ⟨8663, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8664, by decide⟩, .live ⟨8665, by decide⟩),
  (.live ⟨8666, by decide⟩, .live ⟨8667, by decide⟩),
  (.live ⟨8668, by decide⟩, .live ⟨8669, by decide⟩),
  (.live ⟨8670, by decide⟩, .live ⟨8671, by decide⟩),
  (.live ⟨8672, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨8673, by decide⟩),
  (.live ⟨8674, by decide⟩, .live ⟨8675, by decide⟩),
  (.live ⟨8676, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨8677, by decide⟩),
  (.live ⟨8678, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨8679, by decide⟩, .live ⟨8680, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨8681, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨8682, by decide⟩),
  (.live ⟨8683, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8684, by decide⟩, .live ⟨8685, by decide⟩),
  (.live ⟨8686, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨8687, by decide⟩, .live ⟨8688, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨8689, by decide⟩),
  (.live ⟨8690, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8691, by decide⟩, .live ⟨8692, by decide⟩),
  (.live ⟨8693, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨8694, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨8695, by decide⟩),
  (.live ⟨8696, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨8697, by decide⟩, .live ⟨8698, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨8699, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨8700, by decide⟩),
  (.live ⟨8701, by decide⟩, .live ⟨8702, by decide⟩),
  (.live ⟨8703, by decide⟩, .live ⟨8704, by decide⟩),
  (.live ⟨8705, by decide⟩, .live ⟨8706, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨8707, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨8708, by decide⟩, .live ⟨8709, by decide⟩),
  (.live ⟨8710, by decide⟩, .live ⟨8711, by decide⟩),
  (.live ⟨8712, by decide⟩, .live ⟨8713, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨8714, by decide⟩),
  (.live ⟨8715, by decide⟩, .live ⟨8716, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨8717, by decide⟩),
  (.live ⟨8718, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8719, by decide⟩, .live ⟨8720, by decide⟩),
  (.live ⟨8721, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true,false]⟩ [false,true,true,false,true,true,false,false,true,true,false], .live ⟨8722, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,false,true]⟩ [false,false,false,true,true,false,true,true,false,true,false,false,false], .live ⟨8723, by decide⟩),
  (.live ⟨8724, by decide⟩, .live ⟨8725, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5499 < data.size then data[k - 5499]'h else (.missing, .missing)
def part0 : List ℕ := [5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514]
def part1 : List ℕ := [5515, 5516, 5517, 5518, 5519, 5520, 5521, 5522, 5523, 5524, 5525, 5526, 5527, 5528, 5529, 5530]
def part2 : List ℕ := [5531, 5532, 5533, 5534, 5535, 5536, 5537, 5538, 5539, 5540, 5541, 5542, 5543, 5544, 5545, 5546]
def part3 : List ℕ := [5547, 5548, 5549, 5550, 5551, 5552, 5553, 5554, 5555, 5556, 5557, 5558, 5559, 5560, 5561, 5562]
def part4 : List ℕ := [5563, 5564, 5565, 5566, 5567, 5568, 5569, 5570, 5571, 5572, 5573, 5574, 5575, 5576, 5577, 5578]
def part5 : List ℕ := [5579, 5580, 5581, 5582, 5583, 5584, 5585, 5586, 5587, 5588, 5589, 5590, 5591, 5592, 5593, 5594]
def part6 : List ℕ := [5595, 5596, 5597, 5598, 5599, 5600, 5601, 5602, 5603, 5604, 5605, 5606, 5607, 5608, 5609, 5610]
def part7 : List ℕ := [5611, 5612, 5613, 5614, 5615, 5616, 5617, 5618, 5619, 5620, 5621, 5622, 5623, 5624, 5625, 5626]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5499 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5499 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5499 5627 := isem_of_all desc 10263 5499 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05499
