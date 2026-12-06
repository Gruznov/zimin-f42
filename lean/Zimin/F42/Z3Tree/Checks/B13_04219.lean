import Zimin.F42.Z3Tree.SemFull

/-!
# Full tree — branch checks `B13_04219`: parents 4219 … 4346

`data` — the descriptors `(zero, one)` of these parents: `.live j` — the ID of the child; `.cut ⟨A, B, C⟩ z` — a witness
`ABACABA` and the shortest instance suffix of the extension. Not trusted: `chunk_checked` checks both branches of every
ID by `ShortCircuit.branch` (= `checkBranch`) against the words of `rows303`, every live child below 10263
(`brOkD desc 10263`), in 8 explicit parts of at most 16 IDs by `decide +kernel` (kernel reduction only). `chunk_sem` —
its meaning, `ISem 10263 4219 4347` (`SemFull.isem_of_all`).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Checks.B13_04219
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
def data : Array (Branch 77381 × Branch 77381) := #[
  (.cut ⟨[false], [true], [false,true,false]⟩ [false,true,false,false,true,false,false,true,false], .live ⟨6703, by decide⟩),
  (.live ⟨6704, by decide⟩, .live ⟨6705, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true]⟩ [false,false,false,true,false,false,true,true,false,false,false], .live ⟨6706, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true]⟩ [false,true,false,false,true,true,false,true,false], .live ⟨6707, by decide⟩),
  (.live ⟨6708, by decide⟩, .live ⟨6709, by decide⟩),
  (.live ⟨6710, by decide⟩, .live ⟨6711, by decide⟩),
  (.live ⟨6712, by decide⟩, .live ⟨6713, by decide⟩),
  (.live ⟨6714, by decide⟩, .cut ⟨[true], [false], [false,true]⟩ [true,false,true,false,true,true,false,true]),
  (.live ⟨6715, by decide⟩, .live ⟨6716, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨6717, by decide⟩),
  (.live ⟨6718, by decide⟩, .live ⟨6719, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true]⟩ [false,false,false,true,false,true,true,true,false,false,false], .live ⟨6720, by decide⟩),
  (.live ⟨6721, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨6722, by decide⟩, .live ⟨6723, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true]⟩ [false,false,false,true,true,false,false,true,false,false,false], .live ⟨6724, by decide⟩),
  (.live ⟨6725, by decide⟩, .live ⟨6726, by decide⟩),
  (.live ⟨6727, by decide⟩, .live ⟨6728, by decide⟩),
  (.live ⟨6729, by decide⟩, .live ⟨6730, by decide⟩),
  (.live ⟨6731, by decide⟩, .live ⟨6732, by decide⟩),
  (.live ⟨6733, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true]⟩ [false,true,true,false,true,false,true,true,false], .live ⟨6734, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true]⟩ [false,false,false,true,true,false,true,true,false,false,false], .live ⟨6735, by decide⟩),
  (.live ⟨6736, by decide⟩, .live ⟨6737, by decide⟩),
  (.live ⟨6738, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6739, by decide⟩, .live ⟨6740, by decide⟩),
  (.live ⟨6741, by decide⟩, .live ⟨6742, by decide⟩),
  (.live ⟨6743, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true]⟩ [false,false,false,true,true,true,false,true,false,false,false], .live ⟨6744, by decide⟩),
  (.live ⟨6745, by decide⟩, .live ⟨6746, by decide⟩),
  (.live ⟨6747, by decide⟩, .live ⟨6748, by decide⟩),
  (.live ⟨6749, by decide⟩, .live ⟨6750, by decide⟩),
  (.live ⟨6751, by decide⟩, .live ⟨6752, by decide⟩),
  (.live ⟨6753, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,false,false,false], .live ⟨6754, by decide⟩),
  (.live ⟨6755, by decide⟩, .live ⟨6756, by decide⟩),
  (.live ⟨6757, by decide⟩, .live ⟨6758, by decide⟩),
  (.live ⟨6759, by decide⟩, .live ⟨6760, by decide⟩),
  (.live ⟨6761, by decide⟩, .live ⟨6762, by decide⟩),
  (.live ⟨6763, by decide⟩, .live ⟨6764, by decide⟩),
  (.cut ⟨[false], [true], [false,true,true,false]⟩ [false,true,false,false,true,true,false,false,true,false], .live ⟨6765, by decide⟩),
  (.live ⟨6766, by decide⟩, .live ⟨6767, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true]⟩ [true,false,false,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true]⟩ [false,true,false,false,true,true,true,false,true,false], .live ⟨6768, by decide⟩),
  (.live ⟨6769, by decide⟩, .live ⟨6770, by decide⟩),
  (.live ⟨6771, by decide⟩, .live ⟨6772, by decide⟩),
  (.live ⟨6773, by decide⟩, .cut ⟨[true], [false], [false,false,true]⟩ [true,false,true,false,false,true,true,false,true]),
  (.live ⟨6774, by decide⟩, .live ⟨6775, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true]⟩ [false,false,false,true,false,true,false,true,true,false,false,false], .live ⟨6776, by decide⟩),
  (.live ⟨6777, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6778, by decide⟩, .live ⟨6779, by decide⟩),
  (.live ⟨6780, by decide⟩, .live ⟨6781, by decide⟩),
  (.live ⟨6782, by decide⟩, .cut ⟨[true], [false], [true,false,true]⟩ [true,false,true,true,false,true,true,false,true]),
  (.live ⟨6783, by decide⟩, .live ⟨6784, by decide⟩),
  (.cut ⟨[false], [true], [true,true,true,false]⟩ [false,true,false,true,true,true,false,false,true,false], .live ⟨6785, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,false,false,false], .live ⟨6786, by decide⟩),
  (.live ⟨6787, by decide⟩, .cut ⟨[true], [false], [true,true,true]⟩ [true,false,true,true,true,true,true,false,true]),
  (.live ⟨6788, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.live ⟨6789, by decide⟩, .live ⟨6790, by decide⟩),
  (.live ⟨6791, by decide⟩, .live ⟨6792, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true]⟩ [false,true,true,false,false,true,false,true,true,false], .live ⟨6793, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,true]⟩ [false,false,false,true,true,false,false,true,true,false,false,false], .live ⟨6794, by decide⟩),
  (.live ⟨6795, by decide⟩, .live ⟨6796, by decide⟩),
  (.live ⟨6797, by decide⟩, .live ⟨6798, by decide⟩),
  (.live ⟨6799, by decide⟩, .live ⟨6800, by decide⟩),
  (.live ⟨6801, by decide⟩, .cut ⟨[true], [false], [false,false]⟩ [true,false,true,false,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,false]⟩ [false,true,true,false,true,false,false,true,true,false], .live ⟨6802, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,false,true]⟩ [false,false,false,true,true,false,true,false,true,false,false,false], .live ⟨6803, by decide⟩),
  (.live ⟨6804, by decide⟩, .live ⟨6805, by decide⟩),
  (.live ⟨6806, by decide⟩, .live ⟨6807, by decide⟩),
  (.live ⟨6808, by decide⟩, .cut ⟨[true], [false], [true,false]⟩ [true,false,true,true,false,true,false,true]),
  (.cut ⟨[false], [true,true], [true,true]⟩ [false,true,true,false,true,true,false,true,true,false], .live ⟨6809, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,true,true,true]⟩ [false,false,false,true,true,false,true,true,true,false,false,false], .live ⟨6810, by decide⟩),
  (.live ⟨6811, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨6812, by decide⟩, .live ⟨6813, by decide⟩),
  (.cut ⟨[false], [false], [true,true,true,false,false,true]⟩ [false,false,false,true,true,true,false,false,true,false,false,false], .live ⟨6814, by decide⟩),
  (.live ⟨6815, by decide⟩, .live ⟨6816, by decide⟩),
  (.live ⟨6817, by decide⟩, .live ⟨6818, by decide⟩),
  (.live ⟨6819, by decide⟩, .live ⟨6820, by decide⟩),
  (.live ⟨6821, by decide⟩, .cut ⟨[true], [false], [false]⟩ [true,false,true,false,true,false,true]),
  (.live ⟨6822, by decide⟩, .cut ⟨[true], [true], [false,true,false]⟩ [true,true,true,false,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,false,true,true]⟩ [false,false,false,true,true,true,false,true,true,false,false,false], .live ⟨6823, by decide⟩),
  (.live ⟨6824, by decide⟩, .live ⟨6825, by decide⟩),
  (.live ⟨6826, by decide⟩, .live ⟨6827, by decide⟩),
  (.live ⟨6828, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,false,true]⟩ [false,false,false,true,true,true,true,false,true,false,false,false], .live ⟨6829, by decide⟩),
  (.live ⟨6830, by decide⟩, .live ⟨6831, by decide⟩),
  (.live ⟨6832, by decide⟩, .live ⟨6833, by decide⟩),
  (.live ⟨6834, by decide⟩, .live ⟨6835, by decide⟩),
  (.live ⟨6836, by decide⟩, .live ⟨6837, by decide⟩),
  (.live ⟨6838, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,true,true,true,true,true]⟩ [false,false,false,true,true,true,true,true,true,false,false,false], .live ⟨6839, by decide⟩),
  (.live ⟨6840, by decide⟩, .live ⟨6841, by decide⟩),
  (.live ⟨6842, by decide⟩, .live ⟨6843, by decide⟩),
  (.live ⟨6844, by decide⟩, .live ⟨6845, by decide⟩),
  (.cut ⟨[false], [false], [true,false,false,true,false,true,true]⟩ [false,false,false,true,false,false,true,false,true,true,false,false,false], .cut ⟨[true], [false,false], [false,true]⟩ [true,false,false,true,false,true,true,false,false,true]),
  (.cut ⟨[false], [true], [true,true]⟩ [false,true,false,true,true,false,true,false], .live ⟨6846, by decide⟩),
  (.live ⟨6847, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6848, by decide⟩, .live ⟨6849, by decide⟩),
  (.live ⟨6850, by decide⟩, .live ⟨6851, by decide⟩),
  (.live ⟨6852, by decide⟩, .live ⟨6853, by decide⟩),
  (.live ⟨6854, by decide⟩, .live ⟨6855, by decide⟩),
  (.live ⟨6856, by decide⟩, .cut ⟨[true], [true], [false]⟩ [true,true,true,false,true,true,true]),
  (.cut ⟨[false], [false], [true,false,false,true,true,true,true]⟩ [false,false,false,true,false,false,true,true,true,true,false,false,false], .cut ⟨[true], [false,false], [true,true]⟩ [true,false,false,true,true,true,true,false,false,true]),
  (.cut ⟨[false], [true], [false,true,true,true,true]⟩ [false,true,false,false,true,true,true,true,false,true,false], .live ⟨6857, by decide⟩),
  (.live ⟨6858, by decide⟩, .live ⟨6859, by decide⟩),
  (.live ⟨6860, by decide⟩, .cut ⟨[true], [true], [true]⟩ [true,true,true,true,true,true,true]),
  (.cut ⟨[false], [false], [true,false,true,false,false,true,true]⟩ [false,false,false,true,false,true,false,false,true,true,false,false,false], .live ⟨6861, by decide⟩),
  (.live ⟨6862, by decide⟩, .cut ⟨[true], [false], [false,false,true,true]⟩ [true,false,true,false,false,true,true,true,false,true]),
  (.live ⟨6863, by decide⟩, .live ⟨6864, by decide⟩),
  (.cut ⟨[false], [true], [true,true,false]⟩ [false,true,false,true,true,false,false,true,false], .live ⟨6865, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,false,true,true,true]⟩ [false,false,false,true,false,true,false,true,true,true,false,false,false], .live ⟨6866, by decide⟩),
  (.live ⟨6867, by decide⟩, .cut ⟨[true], [false], [true,true]⟩ [true,false,true,true,true,true,false,true]),
  (.live ⟨6868, by decide⟩, .live ⟨6869, by decide⟩),
  (.live ⟨6870, by decide⟩, .cut ⟨[true], [false], [true,false,false,true]⟩ [true,false,true,true,false,false,true,true,false,true]),
  (.live ⟨6871, by decide⟩, .live ⟨6872, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,false,true,true]⟩ [false,false,false,true,false,true,true,false,true,true,false,false,false], .live ⟨6873, by decide⟩),
  (.live ⟨6874, by decide⟩, .cut ⟨[true], [false], [true]⟩ [true,false,true,true,true,false,true]),
  (.live ⟨6875, by decide⟩, .live ⟨6876, by decide⟩),
  (.live ⟨6877, by decide⟩, .cut ⟨[true], [true], [false,false]⟩ [true,true,true,false,false,true,true,true]),
  (.cut ⟨[false], [true], [true,true,true,true,false]⟩ [false,true,false,true,true,true,true,false,false,true,false], .live ⟨6878, by decide⟩),
  (.cut ⟨[false], [false], [true,false,true,true,true,true,true]⟩ [false,false,false,true,false,true,true,true,true,true,false,false,false], .live ⟨6879, by decide⟩),
  (.live ⟨6880, by decide⟩, .cut ⟨[true], [false], [true,true,true,true]⟩ [true,false,true,true,true,true,true,true,false,true]),
  (.live ⟨6881, by decide⟩, .live ⟨6882, by decide⟩),
  (.cut ⟨[false], [true,true], [false,true,false]⟩ [false,true,true,false,false,true,false,false,true,true,false], .live ⟨6883, by decide⟩),
  (.cut ⟨[false], [false], [true,true,false,false,true,false,true]⟩ [false,false,false,true,true,false,false,true,false,true,false,false,false], .cut ⟨[true], [false,false], [false]⟩ [true,false,false,true,false,true,false,false,true]),
  (.cut ⟨[false], [true], [true]⟩ [false,true,false,true,false,true,false], .live ⟨6884, by decide⟩),
  (.live ⟨6885, by decide⟩, .live ⟨6886, by decide⟩),
  (.live ⟨6887, by decide⟩, .live ⟨6888, by decide⟩)
]
def desc (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h : k - 4219 < data.size then data[k - 4219]'h else (.missing, .missing)
def part0 : List ℕ := [4219, 4220, 4221, 4222, 4223, 4224, 4225, 4226, 4227, 4228, 4229, 4230, 4231, 4232, 4233, 4234]
def part1 : List ℕ := [4235, 4236, 4237, 4238, 4239, 4240, 4241, 4242, 4243, 4244, 4245, 4246, 4247, 4248, 4249, 4250]
def part2 : List ℕ := [4251, 4252, 4253, 4254, 4255, 4256, 4257, 4258, 4259, 4260, 4261, 4262, 4263, 4264, 4265, 4266]
def part3 : List ℕ := [4267, 4268, 4269, 4270, 4271, 4272, 4273, 4274, 4275, 4276, 4277, 4278, 4279, 4280, 4281, 4282]
def part4 : List ℕ := [4283, 4284, 4285, 4286, 4287, 4288, 4289, 4290, 4291, 4292, 4293, 4294, 4295, 4296, 4297, 4298]
def part5 : List ℕ := [4299, 4300, 4301, 4302, 4303, 4304, 4305, 4306, 4307, 4308, 4309, 4310, 4311, 4312, 4313, 4314]
def part6 : List ℕ := [4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330]
def part7 : List ℕ := [4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346]
def allParts : List ℕ := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))
theorem parts_exact : allParts = List.range' 4219 128 := by decide +kernel
theorem part0_checked : part0.all (brOkD desc 10263) = true := by decide +kernel
theorem part1_checked : part1.all (brOkD desc 10263) = true := by decide +kernel
theorem part2_checked : part2.all (brOkD desc 10263) = true := by decide +kernel
theorem part3_checked : part3.all (brOkD desc 10263) = true := by decide +kernel
theorem part4_checked : part4.all (brOkD desc 10263) = true := by decide +kernel
theorem part5_checked : part5.all (brOkD desc 10263) = true := by decide +kernel
theorem part6_checked : part6.all (brOkD desc 10263) = true := by decide +kernel
theorem part7_checked : part7.all (brOkD desc 10263) = true := by decide +kernel
theorem chunk_checked : (List.range' 4219 128).all (brOkD desc 10263) = true := by
  rw [← parts_exact]
  exact (all_append_true (brOkD desc 10263) part0 (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))))).mpr ⟨part0_checked, (all_append_true (brOkD desc 10263) part1 (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7))))))).mpr ⟨part1_checked, (all_append_true (brOkD desc 10263) part2 (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7)))))).mpr ⟨part2_checked, (all_append_true (brOkD desc 10263) part3 (part4 ++ (part5 ++ (part6 ++ (part7))))).mpr ⟨part3_checked, (all_append_true (brOkD desc 10263) part4 (part5 ++ (part6 ++ (part7)))).mpr ⟨part4_checked, (all_append_true (brOkD desc 10263) part5 (part6 ++ (part7))).mpr ⟨part5_checked, (all_append_true (brOkD desc 10263) part6 (part7)).mpr ⟨part6_checked, part7_checked⟩⟩⟩⟩⟩⟩⟩
theorem chunk_sem : ISem 10263 4219 4347 := isem_of_all desc 10263 4219 128 chunk_checked
end Zimin.F42.Z3Tree.Checks.B13_04219
