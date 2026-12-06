import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_05627`: parents 5627 … 5754

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 5627 5755` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_05627
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨8726, by decide⟩, .live ⟨8727, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,true,false,false,false], .live ⟨8728, by decide⟩),
  (.live ⟨8729, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨8730, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨8731, by decide⟩, .live ⟨8732, by decide⟩),
  (.live ⟨8733, by decide⟩, .live ⟨8734, by decide⟩),
  (.live ⟨8735, by decide⟩, .cut ⟨[true], [true], [false,false,true,false]⟩ [true,true,true,false,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,false,true,true]⟩ [false,false,false,true,true,true,false,false,true,true,false,false,false], .live ⟨8736, by decide⟩),
  (.live ⟨8737, by decide⟩, .live ⟨8738, by decide⟩),
  (.live ⟨8739, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.live ⟨8740, by decide⟩, .cut ⟨[true], [true], [false,true,false,false]⟩ [true,true,true,false,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,true,false,false,false], .live ⟨8741, by decide⟩),
  (.live ⟨8742, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨8743, by decide⟩, .live ⟨8744, by decide⟩),
  (.live ⟨8745, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.live ⟨8746, by decide⟩, .cut ⟨[true], [true], [false,true,true,false]⟩ [true,true,true,false,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,false,true]⟩ [false,false,false,true,true,true,true,false,false,true,false,false,false], .live ⟨8747, by decide⟩),
  (.live ⟨8748, by decide⟩, .live ⟨8749, by decide⟩),
  (.live ⟨8750, by decide⟩, .live ⟨8751, by decide⟩),
  (.live ⟨8752, by decide⟩, .live ⟨8753, by decide⟩),
  (.live ⟨8754, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨8755, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true,true]⟩ [false,false,false,true,true,true,true,false,true,true,false,false,false], .live ⟨8756, by decide⟩),
  (.live ⟨8757, by decide⟩, .live ⟨8758, by decide⟩),
  (.live ⟨8759, by decide⟩, .live ⟨8760, by decide⟩),
  (.live ⟨8761, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,true,false,true,false,false,false], .live ⟨8762, by decide⟩),
  (.live ⟨8763, by decide⟩, .live ⟨8764, by decide⟩),
  (.live ⟨8765, by decide⟩, .live ⟨8766, by decide⟩),
  (.live ⟨8767, by decide⟩, .live ⟨8768, by decide⟩),
  (.live ⟨8769, by decide⟩, .live ⟨8770, by decide⟩),
  (.live ⟨8771, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨8772, by decide⟩, .live ⟨8773, by decide⟩),
  (.live ⟨8774, by decide⟩, .live ⟨8775, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,false,true]⟩ [true,false,false,true,false,false,false,false,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,false,true,true]⟩ [false,true,false,false,false,false,false,true,true,false,true,false], .live ⟨8776, by decide⟩),
  (.live ⟨8777, by decide⟩, .live ⟨8778, by decide⟩),
  (.live ⟨8779, by decide⟩, .live ⟨8780, by decide⟩),
  (.live ⟨8781, by decide⟩, .live ⟨8782, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,false,true,true]⟩ [true,false,false,true,false,false,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,false,true,true,true]⟩ [false,true,false,false,false,false,true,true,true,false,true,false], .live ⟨8783, by decide⟩),
  (.live ⟨8784, by decide⟩, .live ⟨8785, by decide⟩),
  (.live ⟨8786, by decide⟩, .live ⟨8787, by decide⟩),
  (.live ⟨8788, by decide⟩, .live ⟨8789, by decide⟩),
  (.live ⟨8790, by decide⟩, .live ⟨8791, by decide⟩),
  (.live ⟨8792, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true]⟩ [false,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [false,false,false,true,true,true]⟩ [true,false,false,true,false,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,false,true,true,true,true]⟩ [false,true,false,false,false,true,true,true,true,false,true,false], .live ⟨8793, by decide⟩),
  (.live ⟨8794, by decide⟩, .live ⟨8795, by decide⟩),
  (.live ⟨8796, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8797, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false]⟩ [false,true,false,false,false,false,false,true,false], .live ⟨8798, by decide⟩),
  (.live ⟨8799, by decide⟩, .live ⟨8800, by decide⟩),
  (.live ⟨8801, by decide⟩, .live ⟨8802, by decide⟩),
  (.live ⟨8803, by decide⟩, .live ⟨8804, by decide⟩),
  (.live ⟨8805, by decide⟩, .live ⟨8806, by decide⟩),
  (.live ⟨8807, by decide⟩, .live ⟨8808, by decide⟩),
  (.live ⟨8809, by decide⟩, .cut ⟨[true], [false,false], [false,true,true]⟩ [true,false,false,true,false,true,true,true,false,false,true]),
  (.live ⟨8810, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8811, by decide⟩, .live ⟨8812, by decide⟩),
  (.live ⟨8813, by decide⟩, .live ⟨8814, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false,false,false]⟩ [false,true,false,false,true,true,false,false,false,false,true,false], .live ⟨8815, by decide⟩),
  (.cut ⟨[false], [true,true], [false]⟩ [false,true,true,false,false,false,true,true,false], .live ⟨8816, by decide⟩),
  (.live ⟨8817, by decide⟩, .cut ⟨[true], [false,false], [true,false,true]⟩ [true,false,false,true,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,false,true,true]⟩ [false,true,false,false,true,true,false,true,true,false,true,false], .live ⟨8818, by decide⟩),
  (.live ⟨8819, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8820, by decide⟩, .live ⟨8821, by decide⟩),
  (.live ⟨8822, by decide⟩, .live ⟨8823, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,true,false,false]⟩ [false,true,false,false,true,true,true,false,false,false,true,false], .live ⟨8824, by decide⟩),
  (.live ⟨8825, by decide⟩, .live ⟨8826, by decide⟩),
  (.live ⟨8827, by decide⟩, .live ⟨8828, by decide⟩),
  (.live ⟨8829, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.live ⟨8830, by decide⟩, .cut ⟨[true], [false,false], [true,true,true]⟩ [true,false,false,true,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,true,false,true,false], .live ⟨8831, by decide⟩),
  (.live ⟨8832, by decide⟩, .live ⟨8833, by decide⟩),
  (.cut ⟨[false], [true], [false,false,false,false]⟩ [false,true,false,false,false,false,false,false,true,false], .live ⟨8834, by decide⟩),
  (.live ⟨8835, by decide⟩, .live ⟨8836, by decide⟩),
  (.live ⟨8837, by decide⟩, .cut ⟨[true], [false], [false,false,false,false,true]⟩ [true,false,true,false,false,false,false,true,true,false,true]),
  (.live ⟨8838, by decide⟩, .live ⟨8839, by decide⟩),
  (.cut ⟨[false], [false], [true,true]⟩ [false,false,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true,false,false,false,true]⟩ [true,false,false,true,false,true,false,false,false,true,true,false,false,true]),
  (.live ⟨8840, by decide⟩, .cut ⟨[true], [false], [false,false,false,true,true]⟩ [true,false,true,false,false,false,true,true,true,false,true]),
  (.live ⟨8841, by decide⟩, .live ⟨8842, by decide⟩),
  (.live ⟨8843, by decide⟩, .live ⟨8844, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false]⟩ [false,true,false,true,true,false,false,false,true,false], .live ⟨8845, by decide⟩),
  (.live ⟨8846, by decide⟩, .live ⟨8847, by decide⟩),
  (.live ⟨8848, by decide⟩, .cut ⟨[true], [false,false], [false,true,false,true,true,true]⟩ [true,false,false,true,false,true,false,true,true,true,true,false,false,true]),
  (.live ⟨8849, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨8850, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [false]⟩ [false,false,false,false,false,false,false], .live ⟨8851, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false,false,false,false]⟩ [false,true,false,true,true,false,false,false,false,false,true,false], .live ⟨8852, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false]⟩ [false,true,true,false,false,false,false,true,true,false], .live ⟨8853, by decide⟩),
  (.live ⟨8854, by decide⟩, .live ⟨8855, by decide⟩),
  (.live ⟨8856, by decide⟩, .live ⟨8857, by decide⟩),
  (.live ⟨8858, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,false,true,true]⟩ [true,false,false,true,false,true,true,false,true,true,true,false,false,true]),
  (.live ⟨8859, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨8860, by decide⟩, .live ⟨8861, by decide⟩),
  (.live ⟨8862, by decide⟩, .live ⟨8863, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false,false,false]⟩ [false,true,false,true,true,true,false,false,false,false,true,false], .live ⟨8864, by decide⟩),
  (.live ⟨8865, by decide⟩, .cut ⟨[true], [true], [false,false,false]⟩ [true,true,true,false,false,false,true,true,true]),
  (.live ⟨8866, by decide⟩, .live ⟨8867, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,true,false,false]⟩ [false,true,false,true,true,true,true,false,false,false,true,false], .live ⟨8868, by decide⟩),
  (.live ⟨8869, by decide⟩, .live ⟨8870, by decide⟩),
  (.live ⟨8871, by decide⟩, .cut ⟨[true], [false,false], [false,true,true,true,true,true]⟩ [true,false,false,true,false,true,true,true,true,true,true,false,false,true]),
  (.live ⟨8872, by decide⟩, .live ⟨8873, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,false]⟩ [false,true,true,false,false,false,false,false,false,true,true,false], .live ⟨8874, by decide⟩),
  (.cut ⟨[false], [false], [true]⟩ [false,false,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,false,false]⟩ [true,false,false,true,true,false,false,false,false,false,true,false,false,true]),
  (.live ⟨8875, by decide⟩, .live ⟨8876, by decide⟩),
  (.live ⟨8877, by decide⟩, .live ⟨8878, by decide⟩),
  (.live ⟨8879, by decide⟩, .live ⟨8880, by decide⟩),
  (.cut ⟨[false], [true,true], [false,false,false,true]⟩ [false,true,true,false,false,false,false,true,false,true,true,false], .live ⟨8881, by decide⟩),
  (.live ⟨8882, by decide⟩, .live ⟨8883, by decide⟩),
  (.live ⟨8884, by decide⟩, .live ⟨8885, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true]⟩ [false,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,false]⟩ [true,false,false,true,true,false,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨8886, by decide⟩),
  (.live ⟨8887, by decide⟩, .live ⟨8888, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true]⟩ [false,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,false,false,false,true,true]⟩ [true,false,false,true,true,false,false,false,true,true,true,false,false,true]),
  (.live ⟨8889, by decide⟩, .live ⟨8890, by decide⟩),
  (.live ⟨8891, by decide⟩, .live ⟨8892, by decide⟩),
  (.live ⟨8893, by decide⟩, .live ⟨8894, by decide⟩),
  (.live ⟨8895, by decide⟩, .live ⟨8896, by decide⟩),
  (.cut ⟨[false], [true], [false,false]⟩ [false,true,false,false,false,false,true,false], .live ⟨8897, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,false]⟩ [false,true,true,false,false,true,false,false,false,true,true,false], .live ⟨8898, by decide⟩),
  (.live ⟨8899, by decide⟩, .live ⟨8900, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false,true]⟩ [false,true,true,false,false,true,false,true,false,true,true,false], .live ⟨8901, by decide⟩),
  (.live ⟨8902, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨8903, by decide⟩, .live ⟨8904, by decide⟩),
  (.live ⟨8905, by decide⟩, .live ⟨8906, by decide⟩),
  (.live ⟨8907, by decide⟩, .live ⟨8908, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 5627 < data.size then data[k - 5627]'h else (.missing, .missing)
def part0 : List ℕ := [5627, 5628, 5629, 5630, 5631, 5632, 5633, 5634, 5635, 5636, 5637, 5638, 5639, 5640, 5641, 5642]
def part1 : List ℕ := [5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5656, 5657, 5658]
def part2 : List ℕ := [5659, 5660, 5661, 5662, 5663, 5664, 5665, 5666, 5667, 5668, 5669, 5670, 5671, 5672, 5673, 5674]
def part3 : List ℕ := [5675, 5676, 5677, 5678, 5679, 5680, 5681, 5682, 5683, 5684, 5685, 5686, 5687, 5688, 5689, 5690]
def part4 : List ℕ := [5691, 5692, 5693, 5694, 5695, 5696, 5697, 5698, 5699, 5700, 5701, 5702, 5703, 5704, 5705, 5706]
def part5 : List ℕ := [5707, 5708, 5709, 5710, 5711, 5712, 5713, 5714, 5715, 5716, 5717, 5718, 5719, 5720, 5721, 5722]
def part6 : List ℕ := [5723, 5724, 5725, 5726, 5727, 5728, 5729, 5730, 5731, 5732, 5733, 5734, 5735, 5736, 5737, 5738]
def part7 : List ℕ := [5739, 5740, 5741, 5742, 5743, 5744, 5745, 5746, 5747, 5748, 5749, 5750, 5751, 5752, 5753, 5754]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 5627 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 5627 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 5627 5755 := isem_of_all desc 10263 5627 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_05627
