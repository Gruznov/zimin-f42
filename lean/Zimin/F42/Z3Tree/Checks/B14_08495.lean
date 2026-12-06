import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B14_08495`: parents 8495 … 8622

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 15115
(`brOkD desc 15115`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 15115 8495 8623` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B14_08495
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.live ⟨12707, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨12708, by decide⟩, .live ⟨12709, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨12710, by decide⟩),
  (.live ⟨12711, by decide⟩, .live ⟨12712, by decide⟩),
  (.live ⟨12713, by decide⟩, .live ⟨12714, by decide⟩),
  (.live ⟨12715, by decide⟩, .live ⟨12716, by decide⟩),
  (.live ⟨12717, by decide⟩, .live ⟨12718, by decide⟩),
  (.live ⟨12719, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨12720, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨12721, by decide⟩),
  (.live ⟨12722, by decide⟩, .live ⟨12723, by decide⟩),
  (.live ⟨12724, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12725, by decide⟩, .live ⟨12726, by decide⟩),
  (.live ⟨12727, by decide⟩, .live ⟨12728, by decide⟩),
  (.live ⟨12729, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨12730, by decide⟩),
  (.live ⟨12731, by decide⟩, .live ⟨12732, by decide⟩),
  (.live ⟨12733, by decide⟩, .live ⟨12734, by decide⟩),
  (.live ⟨12735, by decide⟩, .live ⟨12736, by decide⟩),
  (.live ⟨12737, by decide⟩, .live ⟨12738, by decide⟩),
  (.live ⟨12739, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨12740, by decide⟩),
  (.live ⟨12741, by decide⟩, .live ⟨12742, by decide⟩),
  (.live ⟨12743, by decide⟩, .live ⟨12744, by decide⟩),
  (.live ⟨12745, by decide⟩, .live ⟨12746, by decide⟩),
  (.live ⟨12747, by decide⟩, .live ⟨12748, by decide⟩),
  (.live ⟨12749, by decide⟩, .live ⟨12750, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨12751, by decide⟩),
  (.live ⟨12752, by decide⟩, .live ⟨12753, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨12754, by decide⟩),
  (.live ⟨12755, by decide⟩, .live ⟨12756, by decide⟩),
  (.live ⟨12757, by decide⟩, .live ⟨12758, by decide⟩),
  (.live ⟨12759, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨12760, by decide⟩, .live ⟨12761, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨12762, by decide⟩),
  (.live ⟨12763, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12764, by decide⟩, .live ⟨12765, by decide⟩),
  (.live ⟨12766, by decide⟩, .live ⟨12767, by decide⟩),
  (.live ⟨12768, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨12769, by decide⟩, .live ⟨12770, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨12771, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨12772, by decide⟩),
  (.live ⟨12773, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨12774, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨12775, by decide⟩, .live ⟨12776, by decide⟩),
  (.live ⟨12777, by decide⟩, .live ⟨12778, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨12779, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨12780, by decide⟩),
  (.live ⟨12781, by decide⟩, .live ⟨12782, by decide⟩),
  (.live ⟨12783, by decide⟩, .live ⟨12784, by decide⟩),
  (.live ⟨12785, by decide⟩, .live ⟨12786, by decide⟩),
  (.live ⟨12787, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨12788, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨12789, by decide⟩),
  (.live ⟨12790, by decide⟩, .live ⟨12791, by decide⟩),
  (.live ⟨12792, by decide⟩, .live ⟨12793, by decide⟩),
  (.live ⟨12794, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨12795, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨12796, by decide⟩),
  (.live ⟨12797, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨12798, by decide⟩, .live ⟨12799, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨12800, by decide⟩),
  (.live ⟨12801, by decide⟩, .live ⟨12802, by decide⟩),
  (.live ⟨12803, by decide⟩, .live ⟨12804, by decide⟩),
  (.live ⟨12805, by decide⟩, .live ⟨12806, by decide⟩),
  (.live ⟨12807, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨12808, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨12809, by decide⟩),
  (.live ⟨12810, by decide⟩, .live ⟨12811, by decide⟩),
  (.live ⟨12812, by decide⟩, .live ⟨12813, by decide⟩),
  (.live ⟨12814, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨12815, by decide⟩),
  (.live ⟨12816, by decide⟩, .live ⟨12817, by decide⟩),
  (.live ⟨12818, by decide⟩, .live ⟨12819, by decide⟩),
  (.live ⟨12820, by decide⟩, .live ⟨12821, by decide⟩),
  (.live ⟨12822, by decide⟩, .live ⟨12823, by decide⟩),
  (.live ⟨12824, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨12825, by decide⟩),
  (.live ⟨12826, by decide⟩, .live ⟨12827, by decide⟩),
  (.live ⟨12828, by decide⟩, .live ⟨12829, by decide⟩),
  (.live ⟨12830, by decide⟩, .live ⟨12831, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨12832, by decide⟩),
  (.live ⟨12833, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12834, by decide⟩, .live ⟨12835, by decide⟩),
  (.live ⟨12836, by decide⟩, .live ⟨12837, by decide⟩),
  (.live ⟨12838, by decide⟩, .live ⟨12839, by decide⟩),
  (.live ⟨12840, by decide⟩, .live ⟨12841, by decide⟩),
  (.live ⟨12842, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨12843, by decide⟩),
  (.live ⟨12844, by decide⟩, .live ⟨12845, by decide⟩),
  (.live ⟨12846, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨12847, by decide⟩),
  (.live ⟨12848, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨12849, by decide⟩, .live ⟨12850, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨12851, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨12852, by decide⟩),
  (.live ⟨12853, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨12854, by decide⟩, .live ⟨12855, by decide⟩),
  (.live ⟨12856, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨12857, by decide⟩, .live ⟨12858, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨12859, by decide⟩),
  (.live ⟨12860, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12861, by decide⟩, .live ⟨12862, by decide⟩),
  (.live ⟨12863, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨12864, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨12865, by decide⟩),
  (.live ⟨12866, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨12867, by decide⟩, .live ⟨12868, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨12869, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨12870, by decide⟩),
  (.live ⟨12871, by decide⟩, .live ⟨12872, by decide⟩),
  (.live ⟨12873, by decide⟩, .live ⟨12874, by decide⟩),
  (.live ⟨12875, by decide⟩, .live ⟨12876, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,true]⟩ [false,true,true,false,false,true,true,false,true,true,false], .live ⟨12877, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true,true]⟩ [false,false,false,true,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.live ⟨12878, by decide⟩, .live ⟨12879, by decide⟩),
  (.live ⟨12880, by decide⟩, .live ⟨12881, by decide⟩),
  (.live ⟨12882, by decide⟩, .live ⟨12883, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,false,true]⟩ [false,false,false,true,true,false,true,false,false,true,false,false,false], .live ⟨12884, by decide⟩),
  (.live ⟨12885, by decide⟩, .live ⟨12886, by decide⟩),
  (.cut ⟨[false], [true], [true,false]⟩ [false,true,false,true,false,false,true,false], .live ⟨12887, by decide⟩),
  (.live ⟨12888, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨12889, by decide⟩, .live ⟨12890, by decide⟩),
  (.live ⟨12891, by decide⟩, .cut ⟨[true], [false], [true,false,false]⟩ [true,false,true,true,false,false,true,false,true])
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 8495 < data.size then data[k - 8495]'h else (.missing, .missing)
def part0 : List ℕ := [8495, 8496, 8497, 8498, 8499, 8500, 8501, 8502, 8503, 8504, 8505, 8506, 8507, 8508, 8509, 8510]
def part1 : List ℕ := [8511, 8512, 8513, 8514, 8515, 8516, 8517, 8518, 8519, 8520, 8521, 8522, 8523, 8524, 8525, 8526]
def part2 : List ℕ := [8527, 8528, 8529, 8530, 8531, 8532, 8533, 8534, 8535, 8536, 8537, 8538, 8539, 8540, 8541, 8542]
def part3 : List ℕ := [8543, 8544, 8545, 8546, 8547, 8548, 8549, 8550, 8551, 8552, 8553, 8554, 8555, 8556, 8557, 8558]
def part4 : List ℕ := [8559, 8560, 8561, 8562, 8563, 8564, 8565, 8566, 8567, 8568, 8569, 8570, 8571, 8572, 8573, 8574]
def part5 : List ℕ := [8575, 8576, 8577, 8578, 8579, 8580, 8581, 8582, 8583, 8584, 8585, 8586, 8587, 8588, 8589, 8590]
def part6 : List ℕ := [8591, 8592, 8593, 8594, 8595, 8596, 8597, 8598, 8599, 8600, 8601, 8602, 8603, 8604, 8605, 8606]
def part7 : List ℕ := [8607, 8608, 8609, 8610, 8611, 8612, 8613, 8614, 8615, 8616, 8617, 8618, 8619, 8620, 8621, 8622]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 8495 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 15115) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 15115) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 15115) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 15115) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 15115) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 15115) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 15115) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 15115) = true := by decide +kernel
theorem chunk_checked : (List.range' 8495 128).all (brOkD desc 15115) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 15115) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 15115) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 15115) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 15115) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 15115) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 15115) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 15115) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 15115 8495 8623 := isem_of_all desc 15115 8495 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B14_08495
